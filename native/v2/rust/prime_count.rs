#![forbid(unsafe_code)]

use std::env;

const M6: u64 = 30030;
const M6_HALF: u64 = 15015;
const PHI6: u64 = 5760;
const PAT_LEN: usize = 1001;
const HALF_WORDS: usize = 63;
const BLK_WORDS: usize = 16;
const BLK_SHIFT: usize = 4;

const WHEEL_RES: [u64; 8] = [1, 7, 11, 13, 17, 19, 23, 29];
const W30_BIT: [u8; 32] = [
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
];
const W30_LE: [u8; 32] = [
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
];

fn isqrt_u64(n: u64) -> u64 {
    if n < 2 {
        return n;
    }
    let mut r: u64 = 1u64 << ((64 - n.leading_zeros() + 1) >> 1);
    loop {
        let nr = (r + n / r) >> 1;
        if nr >= r {
            return r;
        }
        r = nr;
    }
}

fn icbrt_u64(n: u64) -> u64 {
    if n < 8 {
        return if n > 0 { 1 } else { 0 };
    }
    let mut lo: u64 = 0;
    let mut hi: u64 = 1;
    while hi <= 2642245 && hi * hi * hi <= n {
        lo = hi;
        hi <<= 1;
    }
    if hi > 2642246 {
        hi = 2642246;
    }
    while lo + 1 < hi {
        let mid = lo + ((hi - lo) >> 1);
        if mid <= 2642245 && mid * mid * mid <= n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn small_pi_odd(n: u64) -> u64 {
    if n < 2 {
        return 0;
    }
    if n == 2 {
        return 1;
    }
    let lim = ((n - 1) >> 1) as usize;
    let mut sieve = vec![1u8; lim + 1];
    let r = isqrt_u64(n);
    let r_lim = ((r - 1) >> 1) as usize;
    for i in 1..=r_lim {
        if sieve[i] != 0 {
            let p = (i << 1) + 1;
            let mut j = (p * p - 1) >> 1;
            while j <= lim {
                sieve[j] = 0;
                j += p;
            }
        }
    }
    sieve.iter().map(|&v| v as u64).sum()
}

fn primes_up_to(limit: u64) -> Vec<u64> {
    if limit < 2 {
        return vec![0];
    }
    let odd_lim = ((limit - 1) >> 1) as usize;
    let mut sieve = vec![1u8; odd_lim + 1];
    let r = isqrt_u64(limit);
    let r_lim = ((r - 1) >> 1) as usize;
    for i in 1..=r_lim {
        if sieve[i] != 0 {
            let p = (i << 1) + 1;
            let mut j = (p * p - 1) >> 1;
            while j <= odd_lim {
                sieve[j] = 0;
                j += p;
            }
        }
    }
    let mut primes = vec![0u64, 2u64];
    for i in 1..=odd_lim {
        if sieve[i] != 0 {
            primes.push(((i << 1) + 1) as u64);
        }
    }
    primes
}

fn bisect_right(primes: &[u64], x: u64) -> usize {
    let mut lo: usize = 1;
    let mut hi: usize = primes.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if primes[mid] <= x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo - 1
}

fn build_m6_tables() -> (Vec<u8>, [u64; HALF_WORDS], [u16; HALF_WORDS]) {
    let mut pat = vec![0xFFu8; PAT_LEN];
    for &p in &[7u64, 11u64, 13u64] {
        let step = p << 1;
        let mut k = p;
        while k < M6 {
            let bit = W30_BIT[(k % 30) as usize];
            if bit < 8 {
                pat[(k / 30) as usize] &= 0xFF ^ (1u8 << bit);
            }
            k += step;
        }
    }
    let mut w6_words = [0u64; HALF_WORDS];
    let mut w6_pre = [0u16; HALF_WORDS];
    let mut acc: u64 = 0;
    for wi in 0..HALF_WORDS {
        let base = wi << 3;
        let mut word: u64 = 0;
        for bi in 0..8 {
            let idx = base + bi;
            if idx < 501 {
                word |= (pat[idx] as u64) << (bi << 3);
            }
        }
        w6_words[wi] = word;
        w6_pre[wi] = acc as u16;
        acc += word.count_ones() as u64;
    }
    let mut doubled = Vec::with_capacity(PAT_LEN * 2);
    doubled.extend_from_slice(&pat);
    doubled.extend_from_slice(&pat);
    (doubled, w6_words, w6_pre)
}

fn phi6_half(r: u64, w6_words: &[u64; HALF_WORDS], w6_pre: &[u16; HALF_WORDS]) -> u64 {
    let b = r / 30;
    let rem = r - b * 30;
    let w = (b >> 3) as usize;
    let sh = (b & 7) << 3;
    let mask = ((1u64 << sh) - 1) | ((W30_LE[rem as usize] as u64) << sh);
    (w6_pre[w] as u64) + ((w6_words[w] & mask).count_ones() as u64)
}

fn phi6(x: u64, w6_words: &[u64; HALF_WORDS], w6_pre: &[u16; HALF_WORDS]) -> u64 {
    let q = x / M6;
    let r = x - q * M6;
    if r <= M6_HALF {
        q * PHI6 + phi6_half(r, w6_words, w6_pre)
    } else {
        q * PHI6 + (PHI6 - phi6_half(M6 - 1 - r, w6_words, w6_pre))
    }
}

fn bit_prefix(x: u64, words: &[u64], word_pre: &[u32]) -> u64 {
    let b = x / 30;
    let rem = x - b * 30;
    let w = (b >> 3) as usize;
    let sh = (b & 7) << 3;
    let mask = ((1u64 << sh) - 1) | ((W30_LE[rem as usize] as u64) << sh);
    (word_pre[w] as u64) + ((words[w] & mask).count_ones() as u64)
}

fn bit_prefix_bit(x: u64, words: &[u64], bit: &[u32]) -> u64 {
    let b = x / 30;
    let rem = x - b * 30;
    let w = (b >> 3) as usize;
    let blk = w >> BLK_SHIFT;
    let mut acc: u64 = 0;
    let mut idx = blk;
    while idx > 0 {
        acc += bit[idx] as u64;
        idx -= idx & idx.wrapping_neg();
    }
    let start = blk << BLK_SHIFT;
    for wi in start..w {
        acc += words[wi].count_ones() as u64;
    }
    let sh = (b & 7) << 3;
    let mask = ((1u64 << sh) - 1) | ((W30_LE[rem as usize] as u64) << sh);
    acc + ((words[w] & mask).count_ones() as u64)
}

fn clear_bit_fenwick(b_idx: usize, bit_r: u8, words: &mut [u64], bit: &mut [u32], n_blocks: usize) {
    let wi = b_idx >> 3;
    let bpos = ((b_idx & 7) << 3) + (bit_r as usize);
    let bm = 1u64 << bpos;
    let cur = words[wi];
    if (cur & bm) != 0 {
        words[wi] = cur ^ bm;
        let mut t = (wi >> BLK_SHIFT) + 1;
        while t <= n_blocks {
            bit[t] -= 1;
            t += t & t.wrapping_neg();
        }
    }
}

fn clear_prime(p: u64, words: &mut [u64], bit: &mut [u32], n_blocks: usize, n_bytes: usize) {
    let pb = (p / 30) as usize;
    if pb < n_bytes {
        clear_bit_fenwick(pb, W30_BIT[(p - (pb as u64) * 30) as usize], words, bit, n_blocks);
    }
    let base = (pb as u64) * 30;
    let pu = p as usize;
    for j in 0..8 {
        let mut k = base + WHEEL_RES[j];
        if k < p {
            k += 30;
        }
        let first = k * p;
        let mut b_idx = (first / 30) as usize;
        let bit_r = W30_BIT[(first - (b_idx as u64) * 30) as usize];
        while b_idx < n_bytes {
            clear_bit_fenwick(b_idx, bit_r, words, bit, n_blocks);
            b_idx += pu;
        }
    }
}

fn clear_prime_fast(p: u64, words: &mut [u64], n_bytes: usize) {
    let pb = (p / 30) as usize;
    if pb < n_bytes {
        let wi = pb >> 3;
        let bpos = ((pb & 7) << 3) + (W30_BIT[(p - (pb as u64) * 30) as usize] as usize);
        words[wi] &= !(1u64 << bpos);
    }
    let base = (pb as u64) * 30;
    let pu = p as usize;
    for j in 0..8 {
        let mut k = base + WHEEL_RES[j];
        if k < p {
            k += 30;
        }
        let first = k * p;
        let mut b_idx = (first / 30) as usize;
        let bit_r = W30_BIT[(first - (b_idx as u64) * 30) as usize] as usize;
        while b_idx < n_bytes {
            let wi = b_idx >> 3;
            let bpos = ((b_idx & 7) << 3) + bit_r;
            words[wi] &= !(1u64 << bpos);
            b_idx += pu;
        }
    }
}

fn s1_dfs(
    primes: &[u64],
    a_pi: usize,
    n: u64,
    y: u64,
    w6_words: &[u64; HALF_WORDS],
    w6_pre: &[u16; HALF_WORDS],
    m: u64,
    mu: i64,
    start_i: usize,
) -> i64 {
    let mut acc: i64 = 0;
    for i in start_i..=a_pi {
        let p = primes[i];
        let nm = m * p;
        if nm > y {
            break;
        }
        let nmu = -mu;
        acc += nmu * (phi6(n / nm, w6_words, w6_pre) as i64);
        if nm * p <= y {
            acc += s1_dfs(primes, a_pi, n, y, w6_words, w6_pre, nm, nmu, i + 1);
        }
    }
    acc
}

fn s2_dfs(
    primes: &[u64],
    a_pi: usize,
    n: u64,
    y: u64,
    words: &[u64],
    bit: &[u32],
    p: u64,
    p2: u64,
    m: u64,
    mu: i64,
    next_idx: usize,
) -> i64 {
    let mut acc: i64 = 0;
    for j in next_idx..=a_pi {
        let q = primes[j];
        let nm = m * q;
        if nm > y {
            break;
        }
        let nmu = -mu;
        if nm * p > y {
            let x = n / (nm * p);
            if x >= p2 {
                acc += nmu * (bit_prefix_bit(x, words, bit) as i64);
            }
        }
        if nm * q <= y {
            acc += s2_dfs(primes, a_pi, n, y, words, bit, p, p2, nm, nmu, j + 1);
        }
    }
    acc
}

fn count_primes(n: u64) -> u64 {
    if n < 16384 {
        return small_pi_odd(n);
    }
    let sq = isqrt_u64(n);
    let y = icbrt_u64(n);
    let primes = primes_up_to(sq);
    let b_pi = primes.len() - 1;
    let a_pi = bisect_right(&primes, y);

    let (pat_doubled, w6_words, w6_pre) = build_m6_tables();
    let s1 = (phi6(n, &w6_words, &w6_pre) as i64)
        + s1_dfs(&primes, a_pi, n, y, &w6_words, &w6_pre, 1, 1, 7);

    let max_x = n / (y + 1);
    let n_bytes = ((max_x / 30) + 1) as usize;
    let n_words = (n_bytes + 7) >> 3;
    let mut words = vec![0u64; n_words];
    let mut ppos: usize = 0;
    for wi in 0..n_words {
        let ch = &pat_doubled[ppos..ppos + 8];
        words[wi] = u64::from_le_bytes([
            ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7],
        ]);
        ppos += 8;
        if ppos >= PAT_LEN {
            ppos -= PAT_LEN;
        }
    }

    let n_blocks = (n_words + BLK_WORDS - 1) >> BLK_SHIFT;
    let mut bit = vec![0u32; n_blocks + 1];
    for wi in 0..n_words {
        let c = words[wi].count_ones();
        let mut idx = (wi >> BLK_SHIFT) + 1;
        while idx <= n_blocks {
            bit[idx] += c;
            idx += idx & idx.wrapping_neg();
        }
    }

    let mut s2: i64 = 0;
    let mut first_fast = a_pi + 1;
    for i in 7..=a_pi {
        let p = primes[i];
        let p2 = p * p;
        if p2 > y {
            let lim = n / (p2 * p);
            if lim > p {
                for j in (i + 1)..=a_pi {
                    let q = primes[j];
                    if q > lim {
                        break;
                    }
                    s2 += bit_prefix_bit(n / (p * q), &words, &bit) as i64;
                }
            } else {
                first_fast = i;
                break;
            }
        } else {
            s2 -= s2_dfs(&primes, a_pi, n, y, &words, &bit, p, p2, 1, 1, i + 1);
        }
        clear_prime(p, &mut words, &mut bit, n_blocks, n_bytes);
    }

    for i in first_fast..=a_pi {
        clear_prime_fast(primes[i], &mut words, n_bytes);
    }
    drop(bit);

    let mut word_pre = vec![0u32; n_words];
    let mut wacc: u32 = 0;
    for wi in 0..n_words {
        word_pre[wi] = wacc;
        wacc += words[wi].count_ones();
    }

    for i in 7..=a_pi {
        let p = primes[i];
        let p2 = p * p;
        if p2 <= y {
            continue;
        }
        let lim = n / (p2 * p);
        let mut j_start = i + 1;
        while j_start <= a_pi && primes[j_start] <= lim {
            j_start += 1;
        }
        if j_start > a_pi {
            continue;
        }
        for j in j_start..=a_pi {
            let q = primes[j];
            let x = n / (p * q);
            if x < p {
                s2 += (a_pi - j + 1) as i64;
                break;
            }
            let pi_x = if x <= y {
                bisect_right(&primes, x) as u64
            } else {
                bit_prefix(x, &words, &word_pre) + (a_pi as u64) - 1
            };
            s2 += (pi_x as i64) - (i as i64) + 2;
        }
    }

    let mut p2_sum: i64 = 0;
    for i in (a_pi + 1)..=b_pi {
        let q = n / primes[i];
        let pi_q = bit_prefix(q, &words, &word_pre) + (a_pi as u64) - 1;
        p2_sum += (pi_q as i64) - ((i - 1) as i64);
    }

    (s1 + s2 + (a_pi as i64) - 1 - p2_sum) as u64
}

fn main() {
    let n: u64 = env::args()
        .nth(1)
        .map(|s| s.parse::<u64>().expect("invalid integer"))
        .unwrap_or(10_000_000);
    println!("n={} pi={}", n, count_primes(n));
}
