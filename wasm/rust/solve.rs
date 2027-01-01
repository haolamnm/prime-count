#![no_std]

const MAGIC_30: u64 = 143165577;
const MAGIC_2310: u64 = 14874346;
const MAGIC_64_POW35: u64 = 34359738368;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[inline(always)]
fn isqrt_u32(n: u32) -> u32 {
    if n < 2 {
        return n;
    }
    let mut r = 1u32 << ((32 - n.leading_zeros() + 1) >> 1);
    loop {
        let nr = (r + n / r) >> 1;
        if nr >= r {
            return r;
        }
        r = nr;
    }
}

#[inline(always)]
fn icbrt_u64(n: u64) -> u64 {
    let mut lo = 0u64;
    let mut hi = 256u64;
    while hi * hi * hi <= n {
        hi <<= 1;
    }
    while lo + 1 < hi {
        let mid = (lo + hi) >> 1;
        if mid * mid * mid <= n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

#[unsafe(no_mangle)]
pub extern "C" fn solve(n_in: i64) -> i64 {
    if n_in < 2 {
        return 0;
    }
    if n_in == 2 {
        return 1;
    }
    let n = n_in as u64;
    let n32 = n as u32;

    if n < 16384 {
        let lim = ((n - 1) >> 1) as usize;
        let mut bits = [0u64; 128];
        let r = isqrt_u32(n32) as usize;
        let r_lim = (r - 1) >> 1;
        for i in 1..=r_lim {
            if (bits[(i >> 6) & 127] & (1u64 << (i & 63))) == 0 {
                let p = (i << 1) + 1;
                let mut j = (p * p - 1) >> 1;
                while j <= lim {
                    bits[(j >> 6) & 127] |= 1u64 << (j & 63);
                    j += p;
                }
            }
        }
        let full_w = lim >> 6;
        let mut comp = 0u64;
        for k in 0..full_w {
            comp += bits[k & 127].count_ones() as u64;
        }
        let tail_mask = (2u64 << (lim & 63)) - 1;
        comp += (bits[full_w & 127] & tail_mask).count_ones() as u64;
        return (lim as u64 + 1 - comp) as i64;
    }

    const W30_BIT: [u8; 32] = [
        8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
        8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
    ];
    const W30_LE: [u8; 32] = [
        0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
        15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
    ];

    let sq32 = isqrt_u32(n32);
    let sq = sq32 as u64;
    let r3 = icbrt_u64(n);
    let mut y = r3 + (r3 >> 1);
    if y < r3 + 1 {
        y = r3 + 1;
    }
    if y > 322 {
        y = 322;
    }
    if y > sq {
        y = sq;
    }

    let mut primes = [0u16; 512];
    let mut comp_sq = [0u64; 64];
    let mut b = 1usize;
    primes[1] = 2;
    let odd_lim = ((sq - 1) >> 1) as usize;
    let sq_sq = isqrt_u32(sq32) as usize;
    for i in 1..=odd_lim {
        if (comp_sq[(i >> 6) & 63] & (1u64 << (i & 63))) == 0 {
            let p = (i << 1) + 1;
            b += 1;
            primes[b & 511] = p as u16;
            if p <= sq_sq {
                let mut j = (p * p - 1) >> 1;
                while j <= odd_lim {
                    comp_sq[(j >> 6) & 63] |= 1u64 << (j & 63);
                    j += p;
                }
            }
        }
    }

    let mut a = 0usize;
    while a < b && (primes[(a + 1) & 511] as u64) <= y {
        a += 1;
    }

    let mut w5_bytes = [255u8; 256];
    let mut k7 = 7u64;
    while k7 < 2310 {
        let q30 = (k7 * MAGIC_30) >> 32;
        let bi = W30_BIT[(k7 - q30 * 30) as usize & 31];
        if bi < 8 {
            w5_bytes[q30 as usize & 255] &= !(1u8 << bi);
        }
        k7 += 14;
    }
    let mut k11 = 11u64;
    while k11 < 2310 {
        let q30 = (k11 * MAGIC_30) >> 32;
        let bi = W30_BIT[(k11 - q30 * 30) as usize & 31];
        if bi < 8 {
            w5_bytes[q30 as usize & 255] &= !(1u8 << bi);
        }
        k11 += 22;
    }
    for k in 0..77 {
        w5_bytes[k + 77] = w5_bytes[k];
    }

    let mut w5_words = [0u64; 16];
    let mut w5_pre = [0u16; 16];
    let mut acc5 = 0u64;
    for wi in 0..10 {
        let base = wi << 3;
        let mut word = 0u64;
        let lim_b = if wi == 9 { 5 } else { 8 };
        for j in 0..lim_b {
            word |= (w5_bytes[base + j] as u64) << (j << 3);
        }
        w5_words[wi] = word;
        w5_pre[wi] = acc5 as u16;
        acc5 += word.count_ones() as u64;
    }

    let mut recip35 = [0u64; 128];
    let mut pq = [0u32; 128];
    let mut s1: i64 = {
        let q2310 = (n * MAGIC_2310) >> 35;
        let rem = n - q2310 * 2310;
        let b_idx = (rem * MAGIC_30) >> 32;
        let w_idx = (b_idx >> 3) as usize & 15;
        let sh = (b_idx & 7) << 3;
        let mask = ((1u64 << sh) - 1) | ((W30_LE[(rem - b_idx * 30) as usize & 31] as u64) << sh);
        (q2310 * 480 + w5_pre[w_idx] as u64 + (w5_words[w_idx] & mask).count_ones() as u64) as i64
    };
    for ri in 6..=a {
        let p = primes[ri & 511] as u64;
        let inv_p = (MAGIC_64_POW35 + p - 1) / p;
        recip35[ri & 127] = inv_p;
        let qm = (n * inv_p) >> 35;
        pq[ri & 127] = qm as u32;
        let q2310 = (qm * MAGIC_2310) >> 35;
        let rem = qm - q2310 * 2310;
        let b_idx = (rem * MAGIC_30) >> 32;
        let w_idx = (b_idx >> 3) as usize & 15;
        let sh = (b_idx & 7) << 3;
        let mask = ((1u64 << sh) - 1) | ((W30_LE[(rem - b_idx * 30) as usize & 31] as u64) << sh);
        s1 -= (q2310 * 480 + w5_pre[w_idx] as u64 + (w5_words[w_idx] & mask).count_ones() as u64) as i64;
    }
    for &mv in &[221u32, 247u32, 299u32] {
        if (mv as u64) <= y {
            let qm = (n32 / mv) as u64;
            let q2310 = (qm * MAGIC_2310) >> 35;
            let rem = qm - q2310 * 2310;
            let b_idx = (rem * MAGIC_30) >> 32;
            let w_idx = (b_idx >> 3) as usize & 15;
            let sh = (b_idx & 7) << 3;
            let mask = ((1u64 << sh) - 1) | ((W30_LE[(rem - b_idx * 30) as usize & 31] as u64) << sh);
            s1 += (q2310 * 480 + w5_pre[w_idx] as u64 + (w5_words[w_idx] & mask).count_ones() as u64) as i64;
        }
    }

    let max_xm = (n32 / (y as u32 + 1)) as u64;
    let n_bytes = ((max_xm * MAGIC_30) >> 32) + 1;
    let n_words = ((n_bytes + 7) >> 3) as usize;
    let mut sieve = [0u64; 256];
    let mut blk_cnt = [0u16; 32];
    let mut src_b = 0usize;
    for w_pos in 0..n_words {
        let word = (w5_bytes[src_b] as u64)
            | ((w5_bytes[src_b + 1] as u64) << 8)
            | ((w5_bytes[src_b + 2] as u64) << 16)
            | ((w5_bytes[src_b + 3] as u64) << 24)
            | ((w5_bytes[src_b + 4] as u64) << 32)
            | ((w5_bytes[src_b + 5] as u64) << 40)
            | ((w5_bytes[src_b + 6] as u64) << 48)
            | ((w5_bytes[src_b + 7] as u64) << 56);
        src_b += 8;
        if src_b >= 77 {
            src_b -= 77;
        }
        sieve[w_pos & 255] = word;
        blk_cnt[(w_pos >> 3) & 31] += word.count_ones() as u16;
    }

    let mut s2 = 0i64;
    for si in 6..=a {
        let p = primes[si & 511] as u64;
        let p2 = p * p;
        if p2 > max_xm {
            break;
        }
        let inv_p = recip35[si & 127];
        let m_lo = ((y * inv_p) >> 35) + 1;
        let mut qi = si + 1;
        while qi <= a && (primes[qi & 511] as u64) < m_lo {
            qi += 1;
        }
        while qi <= a {
            let xm = ((pq[qi & 127] as u64) * inv_p) >> 35;
            if xm < p2 {
                break;
            }
            let b_idx = (xm * MAGIC_30) >> 32;
            let w_idx = (b_idx >> 3) as usize;
            let blk = w_idx >> 3;
            let mut acc = 0u64;
            for bj in 0..blk {
                acc += blk_cnt[bj & 31] as u64;
            }
            for wj in (blk << 3)..w_idx {
                acc += sieve[wj & 255].count_ones() as u64;
            }
            let sh = (b_idx & 7) << 3;
            let mask = ((1u64 << sh) - 1) | ((W30_LE[(xm - b_idx * 30) as usize & 31] as u64) << sh);
            acc += (sieve[w_idx & 255] & mask).count_ones() as u64;
            s2 += (acc - (si as u64 - 6)) as i64;
            qi += 1;
        }

        let step2 = p << 1;
        let sb = (step2 * MAGIC_30) >> 32;
        let sr = step2 - sb * 30;
        let mut cb = (p2 * MAGIC_30) >> 32;
        let mut cr = p2 - cb * 30;
        let mut k = p2;
        while k <= max_xm {
            let bit_r = W30_BIT[cr as usize & 31];
            if bit_r < 8 {
                let w_idx = (cb >> 3) as usize & 255;
                let mask = 1u64 << (((cb & 7) << 3) + bit_r as u64);
                if (sieve[w_idx] & mask) != 0 {
                    sieve[w_idx] ^= mask;
                    blk_cnt[(w_idx >> 3) & 31] -= 1;
                }
            }
            k += step2;
            cb += sb;
            cr += sr;
            if cr >= 30 {
                cr -= 30;
                cb += 1;
            }
        }
    }

    let mut word_pre = [0u16; 256];
    let mut w_acc = 0u64;
    for wp in 0..n_words {
        word_pre[wp & 255] = w_acc as u16;
        w_acc += sieve[wp & 255].count_ones() as u64;
    }

    for ei in 6..=a {
        let p = primes[ei & 511] as u64;
        let p2 = p * p;
        let inv_p = recip35[ei & 127];
        let m_lo = ((y * inv_p) >> 35) + 1;
        let q_triv = ((pq[ei & 127] as u64) * inv_p) >> 35;
        let mut lo_triv = if q_triv > p { q_triv } else { p };
        if m_lo - 1 > lo_triv {
            lo_triv = m_lo - 1;
        }
        let mut qi = a;
        if lo_triv < y {
            let b_t = (lo_triv * MAGIC_30) >> 32;
            let w_t = (b_t >> 3) as usize & 255;
            let sh_t = (b_t & 7) << 3;
            let mk_t = ((1u64 << sh_t) - 1) | ((W30_LE[(lo_triv - b_t * 30) as usize & 31] as u64) << sh_t);
            let pi_t = word_pre[w_t] as u64 + (sieve[w_t] & mk_t).count_ones() as u64 + 4;
            s2 += (a as u64 - pi_t) as i64;
            qi = pi_t as usize;
        }
        while qi > ei {
            if (primes[qi & 511] as u64) < m_lo {
                break;
            }
            let xm = ((pq[qi & 127] as u64) * inv_p) >> 35;
            if xm >= p2 {
                break;
            }
            let b_idx = (xm * MAGIC_30) >> 32;
            let w_idx = (b_idx >> 3) as usize & 255;
            let sh = (b_idx & 7) << 3;
            let mask = ((1u64 << sh) - 1) | ((W30_LE[(xm - b_idx * 30) as usize & 31] as u64) << sh);
            let pi_xm = word_pre[w_idx] as u64 + (sieve[w_idx] & mask).count_ones() as u64 + 4;
            s2 += (pi_xm - ei as u64 + 2) as i64;
            qi -= 1;
        }
    }

    let mut p2_sum = 0i64;
    for pi in (a + 1)..=b {
        let q = (n32 / (primes[pi & 511] as u32)) as u64;
        let b_idx = (q * MAGIC_30) >> 32;
        let w_idx = (b_idx >> 3) as usize & 255;
        let sh = (b_idx & 7) << 3;
        let mask = ((1u64 << sh) - 1) | ((W30_LE[(q - b_idx * 30) as usize & 31] as u64) << sh);
        let pi_q = word_pre[w_idx] as u64 + (sieve[w_idx] & mask).count_ones() as u64 + 4;
        p2_sum += (pi_q - (pi as u64 - 1)) as i64;
    }

    s1 + s2 + a as i64 - 1 - p2_sum
}
