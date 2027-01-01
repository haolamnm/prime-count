#![forbid(unsafe_code)]

use std::env;

const W30_BIT: [u8; 30] = [
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8,
    8, 2, 8, 3, 8, 8, 8, 4, 8, 5,
    8, 8, 8, 6, 8, 8, 8, 8, 8, 7,
];

const W30_RES: [u8; 8] = [1, 7, 11, 13, 17, 19, 23, 29];

const W30_LE: [u8; 30] = [
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3,
    3, 7, 7, 15, 15, 15, 15, 31, 31, 63,
    63, 63, 63, 127, 127, 127, 127, 127, 127, 255,
];

const W30_GAPS: [u8; 8] = [6, 4, 2, 4, 2, 4, 6, 2];

#[inline(always)]
fn isqrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let bits = 64 - n.leading_zeros();
    let mut x = 1u64 << ((bits + 1) >> 1);
    loop {
        let nx = (x + n / x) >> 1;
        if nx >= x {
            return x;
        }
        x = nx;
    }
}

#[inline(always)]
fn icbrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let bits = 64 - n.leading_zeros();
    let mut x = 1u64 << ((bits + 2) / 3);
    loop {
        let x2 = x * x;
        let nx = (2 * x + n / x2) / 3;
        if nx >= x {
            return x;
        }
        x = nx;
    }
}

fn small_pi(n: u64) -> u64 {
    if n < 2 {
        return 0;
    }
    if n == 2 {
        return 1;
    }
    let lim = ((n - 1) >> 1) as usize;
    let n_words = (lim >> 6) + 1;
    let mut bits = vec![0u64; n_words];
    let r = isqrt_u64(n) as usize;
    let r_lim = (r - 1) >> 1;
    for i in 1..=r_lim {
        if (bits[i >> 6] & (1u64 << (i & 63))) == 0 {
            let p = (i << 1) + 1;
            let mut j = (p * p - 1) >> 1;
            while j <= lim {
                bits[j >> 6] |= 1u64 << (j & 63);
                j += p;
            }
        }
    }
    let full_w = lim >> 6;
    let mut comp = 0u64;
    for &w in &bits[..full_w] {
        comp += w.count_ones() as u64;
    }
    let tail_mask = (2u64 << (lim & 63)) - 1;
    comp += (bits[full_w] & tail_mask).count_ones() as u64;
    lim as u64 + 1 - comp
}

struct Wheel6 {
    bytes: [u8; 1017],
    words: [u64; 126],
    pre: [u16; 126],
}

fn build_wheel6() -> Wheel6 {
    let mut bytes = [0xFFu8; 1017];
    for &p in &[7usize, 11, 13] {
        let mut k = p;
        while k < 30030 {
            let bi = W30_BIT[k % 30];
            if bi < 8 {
                bytes[k / 30] &= !(1u8 << bi);
            }
            k += p << 1;
        }
    }
    for i in 0..16 {
        bytes[1001 + i] = bytes[i];
    }
    let mut words = [0u64; 126];
    let mut pre = [0u16; 126];
    let mut acc = 0u64;
    for wi in 0..126 {
        let base = wi << 3;
        let mut word = 0u64;
        let lim = if base + 8 <= 1001 { 8 } else { 1001 - base };
        for j in 0..lim {
            word |= (bytes[base + j] as u64) << (j << 3);
        }
        words[wi] = word;
        pre[wi] = acc as u16;
        acc += word.count_ones() as u64;
    }
    Wheel6 { bytes, words, pre }
}

#[inline(always)]
fn phi6(x: u64, w6: &Wheel6) -> u64 {
    if x == 0 {
        return 0;
    }
    let q = x / 30030;
    let rem = (x - q * 30030) as usize;
    let b_idx = rem / 30;
    let w_idx = b_idx >> 3;
    let sh = (b_idx & 7) << 3;
    let mask = ((1u64 << sh) - 1) | ((W30_LE[rem - b_idx * 30] as u64) << sh);
    q * 5760 + w6.pre[w_idx] as u64 + (w6.words[w_idx] & mask).count_ones() as u64
}

fn sieve_primes_u32(limit: u64) -> Vec<u32> {
    let est = if limit < 100 {
        32
    } else {
        ((limit as f64) / (0.85 * (limit as f64).ln())) as usize + 64
    };
    let mut primes = Vec::with_capacity(est + 2);
    primes.push(0);
    if limit >= 2 {
        primes.push(2);
    }
    if limit >= 3 {
        primes.push(3);
    }
    if limit >= 5 {
        primes.push(5);
    }
    if limit < 7 {
        return primes;
    }

    let r = isqrt_u64(limit);
    let small_lim = ((r - 1) >> 1) as usize;
    let mut scomp = vec![0u8; small_lim + 1];
    let mut sp = Vec::new();
    for i in 1..=small_lim {
        if scomp[i] == 0 {
            let p = ((i << 1) + 1) as u64;
            if p >= 7 {
                sp.push(p as u32);
            }
            if p * p <= r {
                let mut j = ((p * p - 1) >> 1) as usize;
                while j <= small_lim {
                    scomp[j] = 1;
                    j += p as usize;
                }
            }
        }
    }

    const SEG_BYTES: usize = 32768;
    const SEG_SPAN: u64 = (SEG_BYTES as u64) * 30;
    let mut seg = vec![0xFFu8; SEG_BYTES + 16];
    let mut next_val: Vec<u64> = sp.iter().map(|&p| (p as u64) * (p as u64)).collect();
    let mut next_wi: Vec<u8> = sp.iter().map(|&p| W30_BIT[(p as usize) % 30]).collect();

    let mut low = 0u64;
    while low <= limit {
        let high = (low + SEG_SPAN - 1).min(limit);
        let n_b = ((high - low) / 30 + 1) as usize;
        seg[..n_b].fill(0xFF);
        if low == 0 {
            seg[0] &= !1u8;
        }
        for i in 0..sp.len() {
            let p = sp[i] as u64;
            let mut k = next_val[i];
            let mut wi = next_wi[i] as usize;
            while k <= high {
                let off = (k - low) as usize;
                seg[off / 30] &= !(1u8 << W30_BIT[off % 30]);
                k += p * (W30_GAPS[wi] as u64);
                wi = (wi + 1) & 7;
            }
            next_val[i] = k;
            next_wi[i] = wi as u8;
        }
        for bi in 0..n_b {
            let mut bits = seg[bi];
            let base = low + (bi as u64) * 30;
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                let val = base + W30_RES[tz] as u64;
                if val <= high {
                    primes.push(val as u32);
                }
                bits &= bits - 1;
            }
        }
        low += SEG_SPAN;
    }
    primes
}

#[inline(always)]
fn fill_presieve_u64(sieve: &mut [u64], low_bytes: u64, w6: &Wheel6) {
    let mut src = (low_bytes % 1001) as usize;
    let wb = &w6.bytes;
    for slot in sieve.iter_mut() {
        *slot = u64::from_le_bytes([
            wb[src], wb[src + 1], wb[src + 2], wb[src + 3],
            wb[src + 4], wb[src + 5], wb[src + 6], wb[src + 7],
        ]);
        src += 8;
        if src >= 1001 {
            src -= 1001;
        }
    }
}

#[inline(always)]
fn count_seg_range(sieve: &[u64], blk_cnt: &[u16], off: usize) -> u64 {
    let b_idx = off / 30;
    let w_idx = b_idx >> 3;
    let blk = w_idx >> 4;
    let mut acc = 0u64;
    for &c in &blk_cnt[..blk] {
        acc += c as u64;
    }
    for &w in &sieve[(blk << 4)..w_idx] {
        acc += w.count_ones() as u64;
    }
    let sh = (b_idx & 7) << 3;
    let mask = ((1u64 << sh) - 1) | ((W30_LE[off - b_idx * 30] as u64) << sh);
    acc + (sieve[w_idx] & mask).count_ones() as u64
}

fn prime_count_dr(x: u64) -> u64 {
    if x < 100_000 {
        return small_pi(x);
    }

    let x2 = isqrt_u64(x);
    let x3 = icbrt_u64(x);

    let alpha = if x >= 1_000_000_000_000_000 {
        16.0
    } else if x >= 100_000_000_000_000 {
        12.0
    } else if x >= 10_000_000_000_000 {
        9.0
    } else if x >= 1_000_000_000_000 {
        6.5
    } else if x >= 100_000_000_000 {
        4.5
    } else if x >= 10_000_000_000 {
        3.0
    } else if x >= 1_000_000_000 {
        2.0
    } else {
        1.5
    };

    let mut y = ((x3 as f64) * alpha) as u64;
    if y <= x3 {
        y = x3 + 1;
    }
    if y < 17 {
        y = 17;
    }
    if y > x2 {
        y = x2;
    }
    let z = x / y;

    let primes = sieve_primes_u32(x2);
    let n_primes = primes.len() - 1;
    let mut a = 0usize;
    while a < n_primes && (primes[a + 1] as u64) <= y {
        a += 1;
    }
    const C: usize = 6;
    let pc = primes[C];

    let y_sz = y as usize;
    let mut pi_y = vec![0u32; y_sz + 1];
    let mut lpf = vec![0u32; y_sz + 1];
    let mut mu = vec![1i8; y_sz + 1];
    {
        let mut cur = 0usize;
        for v in 0..=y_sz {
            if cur < a && (primes[cur + 1] as usize) == v {
                cur += 1;
            }
            pi_y[v] = cur as u32;
        }
        lpf[1] = u32::MAX;
        for i in 1..=a {
            let p = primes[i] as usize;
            let mut m = p;
            while m <= y_sz {
                if lpf[m] == 0 {
                    lpf[m] = p as u32;
                }
                mu[m] = -mu[m];
                m += p;
            }
            let p2 = (p as u64) * (p as u64);
            if p2 <= y {
                let step = p2 as usize;
                let mut m = step;
                while m <= y_sz {
                    mu[m] = 0;
                    m += step;
                }
            }
        }
    }

    let w6 = build_wheel6();

    let mut s0 = 0i64;
    for m in 1..=y_sz {
        if mu[m] != 0 && lpf[m] > pc {
            s0 += (mu[m] as i64) * (phi6(x / (m as u64), &w6) as i64);
        }
    }

    let mut s2_triv = 0i64;
    let mut s2_easy = 0i64;
    let sq_y = isqrt_u64(y) as usize;
    let mut b_sq_y = pi_y[sq_y] as usize;
    if b_sq_y < C {
        b_sq_y = C;
    }

    for b in (C + 1)..=b_sq_y {
        let p = primes[b] as u64;
        let xp = x / p;
        let xp2 = xp / p;
        let xp3 = xp2 / p;
        let m_lo = y / p + 1;
        let m_hi = xp.min(y);
        let m_triv_start = (xp2 + 1).max(m_lo);
        for m in (m_triv_start as usize)..=(m_hi as usize) {
            if mu[m] != 0 && (lpf[m] as u64) > p {
                s2_triv -= mu[m] as i64;
            }
        }
        let m_easy_lo = (xp3 + 1).max(m_lo);
        let m_easy_hi = xp2.min(m_hi);
        if m_easy_lo <= m_easy_hi {
            for m in (m_easy_lo as usize)..=(m_easy_hi as usize) {
                if mu[m] != 0 && (lpf[m] as u64) > p {
                    let w = (xp / (m as u64)) as usize;
                    s2_easy -= (mu[m] as i64) * ((pi_y[w] as i64) - (b as i64) + 2);
                }
            }
        }
    }

    for b in (b_sq_y + 1)..=a {
        let p = primes[b] as u64;
        let xp = x / p;
        let xp2 = xp / p;
        let xp3 = xp2 / p;
        let m_lo = (y / p + 1).max(p + 1);
        let m_hi = xp.min(y);
        if m_lo > m_hi {
            continue;
        }
        let t_lo = (xp2 + 1).max(m_lo);
        if t_lo <= m_hi {
            s2_triv += (pi_y[m_hi as usize] - pi_y[(t_lo - 1) as usize]) as i64;
        }
        let e_lo = (xp / (y + 1) + 1).max(xp3 + 1).max(m_lo);
        let e_hi = xp2.min(m_hi);
        if e_lo <= e_hi {
            let qi_start = pi_y[(e_lo - 1) as usize] as usize + 1;
            let qi_end = pi_y[e_hi as usize] as usize;
            for qi in qi_start..=qi_end {
                let w = (xp / (primes[qi] as u64)) as usize;
                s2_easy += (pi_y[w] as i64) - (b as i64) + 2;
            }
        }
    }

    let mut b_hard_max = a;
    while b_hard_max > C && (primes[b_hard_max] as u64) * (primes[b_hard_max] as u64) > z {
        b_hard_max -= 1;
    }

    let mut s2_hard = 0i64;
    if b_hard_max > C {
        const SEG_WORDS: usize = 1024;
        const SEG_SPAN: u64 = (SEG_WORDS as u64) * 240;
        let mut sieve = vec![0u64; SEG_WORDS];
        let mut blk_cnt = vec![0u16; SEG_WORDS >> 4];
        let mut phi_prev = vec![0u64; b_hard_max + 1];
        let mut next_val = vec![0u64; b_hard_max + 1];
        let mut next_wi = vec![0u8; b_hard_max + 1];
        for b in (C + 1)..=b_hard_max {
            next_val[b] = primes[b] as u64;
            next_wi[b] = 0;
        }

        let mut low = 0u64;
        while low <= z {
            let high = (low + SEG_SPAN).min(z + 1);
            let last_off = (high - 1 - low) as usize;
            let last_b = last_off / 30;
            let n_w = (last_b + 8) >> 3;
            fill_presieve_u64(&mut sieve[..n_w], low / 30, &w6);
            let last_w = last_b >> 3;
            let last_sh = (last_b & 7) << 3;
            let valid_mask = ((1u64 << last_sh) - 1) | ((W30_LE[last_off - last_b * 30] as u64) << last_sh);
            sieve[last_w] &= valid_mask;

            let n_blks = (n_w + 15) >> 4;
            blk_cnt[..n_blks].fill(0);
            let mut seg_live = 0u64;
            for w in 0..n_w {
                let pc_w = sieve[w].count_ones() as u64;
                blk_cnt[w >> 4] += pc_w as u16;
                seg_live += pc_w;
            }

            for b in (C + 1)..=b_hard_max {
                let p = primes[b] as u64;
                let p2 = p * p;

                if p2 < high {
                    let xp = x / p;
                    let m_lo = (y / p + 1).max(xp / high + 1);
                    let mut m_hi = (xp / p2).min(y);
                    if low > 0 {
                        m_hi = m_hi.min(xp / low);
                    }
                    if m_lo <= m_hi {
                        if b > b_sq_y {
                            let start_m = m_lo.max(p + 1);
                            if start_m <= m_hi {
                                let qi_s = pi_y[(start_m - 1) as usize] as usize + 1;
                                let qi_e = pi_y[m_hi as usize] as usize;
                                for qi in qi_s..=qi_e {
                                    let w = xp / (primes[qi] as u64);
                                    let phi_v = phi_prev[b] + count_seg_range(&sieve, &blk_cnt, (w - low) as usize);
                                    s2_hard += phi_v as i64;
                                }
                            }
                        } else {
                            for m in (m_lo as usize)..=(m_hi as usize) {
                                if mu[m] != 0 && (lpf[m] as u64) > p {
                                    let w = xp / (m as u64);
                                    let phi_v = phi_prev[b] + count_seg_range(&sieve, &blk_cnt, (w - low) as usize);
                                    s2_hard -= (mu[m] as i64) * (phi_v as i64);
                                }
                            }
                        }
                    }
                }

                phi_prev[b] += seg_live;

                let mut k = next_val[b];
                let mut wi = next_wi[b] as usize;
                while k < high {
                    let off = (k - low) as usize;
                    let b_idx = off / 30;
                    let w_idx = b_idx >> 3;
                    let bit = 1u64 << (((b_idx & 7) << 3) + W30_BIT[off - b_idx * 30] as usize);
                    if (sieve[w_idx] & bit) != 0 {
                        sieve[w_idx] ^= bit;
                        blk_cnt[w_idx >> 4] -= 1;
                        seg_live -= 1;
                    }
                    k += p * (W30_GAPS[wi] as u64);
                    wi = (wi + 1) & 7;
                }
                next_val[b] = k;
                next_wi[b] = wi as u8;
            }
            low += SEG_SPAN;
        }
    }

    let mut p2_sum = 0i64;
    {
        let z_sq = isqrt_u64(z);
        let mut sp_cnt = 0usize;
        while sp_cnt < n_primes && (primes[sp_cnt + 1] as u64) <= z_sq {
            sp_cnt += 1;
        }

        const SEG_WORDS: usize = 4096;
        const SEG_SPAN: u64 = (SEG_WORDS as u64) * 240;
        let mut sieve = vec![0u64; SEG_WORDS];
        let mut word_pre = vec![0u32; SEG_WORDS + 1];
        let mut next_val = vec![0u64; sp_cnt + 2];
        let mut next_wi = vec![0u8; sp_cnt + 2];
        let mut easy_q = vec![0u32; a + 2];

        for i in (C + 1)..=sp_cnt {
            let p = primes[i] as u64;
            next_val[i] = p * p;
            next_wi[i] = W30_BIT[(p % 30) as usize];
        }

        let mut p2_idx = n_primes;
        while p2_idx > a && x / (primes[p2_idx] as u64) <= y {
            p2_sum += pi_y[(x / (primes[p2_idx] as u64)) as usize] as i64 - (p2_idx as i64 - 1);
            p2_idx -= 1;
        }

        for b in (b_sq_y + 1)..=a {
            let p = primes[b] as u64;
            let xp = x / p;
            let max_q = (xp / (y + 1)).min(y);
            easy_q[b] = if max_q > p { pi_y[max_q as usize] } else { 0 };
        }

        let mut pi_base = 6u64;
        let mut low = 0u64;
        while low <= z {
            let high = (low + SEG_SPAN).min(z + 1);
            let last_off = (high - 1 - low) as usize;
            let last_b = last_off / 30;
            let n_w = (last_b + 8) >> 3;
            fill_presieve_u64(&mut sieve[..n_w], low / 30, &w6);
            if low == 0 {
                sieve[0] &= !1u64;
            }
            let last_w = last_b >> 3;
            let last_sh = (last_b & 7) << 3;
            let valid_mask = ((1u64 << last_sh) - 1) | ((W30_LE[last_off - last_b * 30] as u64) << last_sh);
            sieve[last_w] &= valid_mask;

            for i in (C + 1)..=sp_cnt {
                let mut k = next_val[i];
                if k >= high {
                    continue;
                }
                let p = primes[i] as u64;
                let mut wi = next_wi[i] as usize;
                while k < high {
                    let off = (k - low) as usize;
                    let b_idx = off / 30;
                    sieve[b_idx >> 3] &= !(1u64 << (((b_idx & 7) << 3) + W30_BIT[off - b_idx * 30] as usize));
                    k += p * (W30_GAPS[wi] as u64);
                    wi = (wi + 1) & 7;
                }
                next_val[i] = k;
                next_wi[i] = wi as u8;
            }

            let mut acc = 0u32;
            for w in 0..n_w {
                word_pre[w] = acc;
                acc += sieve[w].count_ones();
            }

            if high > y + 1 {
                while p2_idx > a {
                    let w = x / (primes[p2_idx] as u64);
                    if w >= high {
                        break;
                    }
                    if w >= low {
                        let off = (w - low) as usize;
                        let b_idx = off / 30;
                        let w_idx = b_idx >> 3;
                        let sh = (b_idx & 7) << 3;
                        let mask = ((1u64 << sh) - 1) | ((W30_LE[off - b_idx * 30] as u64) << sh);
                        let pi_w = pi_base + word_pre[w_idx] as u64 + (sieve[w_idx] & mask).count_ones() as u64;
                        p2_sum += pi_w as i64 - (p2_idx as i64 - 1);
                    }
                    p2_idx -= 1;
                }

                for b in (b_sq_y + 1)..=a {
                    let mut qi = easy_q[b] as usize;
                    if qi <= b {
                        continue;
                    }
                    let p = primes[b] as u64;
                    let p2 = p * p;
                    if p2 <= low {
                        continue;
                    }
                    let xp = x / p;
                    let m_lo = y / p + 1;
                    while qi > b {
                        let q = primes[qi] as u64;
                        if q < m_lo {
                            qi = 0;
                            break;
                        }
                        let w = xp / q;
                        if w >= high {
                            break;
                        }
                        if w >= p2 {
                            qi = 0;
                            break;
                        }
                        if w >= low && w > y {
                            let off = (w - low) as usize;
                            let b_idx = off / 30;
                            let w_idx = b_idx >> 3;
                            let sh = (b_idx & 7) << 3;
                            let mask = ((1u64 << sh) - 1) | ((W30_LE[off - b_idx * 30] as u64) << sh);
                            let pi_w = pi_base + word_pre[w_idx] as u64 + (sieve[w_idx] & mask).count_ones() as u64;
                            s2_easy += pi_w as i64 - b as i64 + 2;
                        }
                        qi -= 1;
                    }
                    easy_q[b] = qi as u32;
                }
            }

            pi_base += acc as u64;
            low += SEG_SPAN;
        }
    }

    (s0 + s2_triv + s2_easy + s2_hard + a as i64 - 1 - p2_sum) as u64
}

fn main() {
    let n: u64 = env::args()
        .nth(1)
        .map(|s| s.parse().expect("invalid n"))
        .unwrap_or(10_000_000);
    let res = prime_count_dr(n);
    println!("n={} pi={}", n, res);
}
