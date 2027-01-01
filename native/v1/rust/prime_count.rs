#![forbid(unsafe_code)]

use std::env;

const SEG_BYTES: usize = 32768;
const SEG_SPAN: u64 = (SEG_BYTES as u64) * 30;
const PAT_LEN: usize = 1001;
const WHEEL_RES: [u64; 8] = [1, 7, 11, 13, 17, 19, 23, 29];
const W30_BIT: [u8; 32] = [
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
];
const W30_LE: [u8; 32] = [
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
];
const SMALL_PI: [u64; 17] = [
    0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6,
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

fn small_primes_from_17(limit: u64) -> Vec<u64> {
    if limit < 17 {
        return Vec::new();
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
    let mut primes = Vec::new();
    for i in 8..=odd_lim {
        if sieve[i] != 0 {
            primes.push(((i << 1) + 1) as u64);
        }
    }
    primes
}

fn build_presieve_pattern() -> Vec<u8> {
    let mut pat = vec![0xFFu8; PAT_LEN];
    for &p in &[7u64, 11u64, 13u64] {
        let step = p << 1;
        let mut k = p;
        while k < 30030 {
            let bit = W30_BIT[(k % 30) as usize];
            if bit < 8 {
                pat[(k / 30) as usize] &= 0xFF ^ (1u8 << bit);
            }
            k += step;
        }
    }
    let mut doubled = Vec::with_capacity(PAT_LEN * 2);
    doubled.extend_from_slice(&pat);
    doubled.extend_from_slice(&pat);
    doubled
}

fn count_primes(n: u64) -> u64 {
    if n <= 16 {
        return SMALL_PI[n as usize];
    }
    let sq = isqrt_u64(n);
    let primes = small_primes_from_17(sq);
    let pat_doubled = build_presieve_pattern();

    let mut seg = vec![0u8; SEG_BYTES];
    let mut active_p: Vec<u64> = Vec::with_capacity(primes.len());
    let mut active_off: Vec<[usize; 8]> = Vec::with_capacity(primes.len());
    let mut active_mask: Vec<[u8; 8]> = Vec::with_capacity(primes.len());

    let mut next_idx: usize = 0;
    let mut pat_pos: usize = 0;
    let mut total: u64 = 6;
    let mut seg_low_byte: u64 = 0;
    let max_byte: u64 = n / 30;

    while seg_low_byte <= max_byte {
        let seg_low_int = seg_low_byte * 30;
        let seg_end_int = seg_low_int + SEG_SPAN;

        let mut pos: usize = 0;
        while pos < SEG_BYTES {
            let mut chunk = SEG_BYTES - pos;
            if chunk > PAT_LEN {
                chunk = PAT_LEN;
            }
            seg[pos..pos + chunk].copy_from_slice(&pat_doubled[pat_pos..pat_pos + chunk]);
            pos += chunk;
            pat_pos += chunk;
            if pat_pos >= PAT_LEN {
                pat_pos -= PAT_LEN;
            }
        }

        if seg_low_byte == 0 {
            seg[0] &= 0xFE;
        }

        while next_idx < primes.len() {
            let p = primes[next_idx];
            if p * p >= seg_end_int {
                break;
            }
            let base = (p / 30) * 30;
            let mut offs = [0usize; 8];
            let mut masks = [0u8; 8];
            for j in 0..8 {
                let mut k = base + WHEEL_RES[j];
                if k < p {
                    k += 30;
                }
                let first = k * p;
                offs[j] = ((first / 30) - seg_low_byte) as usize;
                masks[j] = 0xFF ^ (1u8 << W30_BIT[(first % 30) as usize]);
            }
            active_p.push(p);
            active_off.push(offs);
            active_mask.push(masks);
            next_idx += 1;
        }

        let is_last = seg_low_byte + (SEG_BYTES as u64) > max_byte;
        let seg_bytes_used = if is_last {
            ((max_byte - seg_low_byte) + 1) as usize
        } else {
            SEG_BYTES
        };

        for ai in 0..active_p.len() {
            let p = active_p[ai] as usize;
            let offs = &mut active_off[ai];
            let masks = &active_mask[ai];
            for j in 0..8 {
                let mut idx = offs[j];
                let m = masks[j];
                while idx < seg_bytes_used {
                    seg[idx] &= m;
                    idx += p;
                }
                offs[j] = idx - seg_bytes_used;
            }
        }

        if is_last {
            let last_byte = (max_byte - seg_low_byte) as usize;
            seg[last_byte] &= W30_LE[(n % 30) as usize];
            for b in &mut seg[last_byte + 1..seg_bytes_used] {
                *b = 0;
            }
            let slice = &seg[..seg_bytes_used];
            let mut chunks = slice.chunks_exact(8);
            for ch in &mut chunks {
                let word = u64::from_le_bytes([
                    ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7],
                ]);
                total += word.count_ones() as u64;
            }
            let rem = chunks.remainder();
            if !rem.is_empty() {
                let mut buf = [0u8; 8];
                buf[..rem.len()].copy_from_slice(rem);
                total += u64::from_le_bytes(buf).count_ones() as u64;
            }
        } else {
            for ch in seg.chunks_exact(8) {
                let word = u64::from_le_bytes([
                    ch[0], ch[1], ch[2], ch[3], ch[4], ch[5], ch[6], ch[7],
                ]);
                total += word.count_ones() as u64;
            }
        }

        seg_low_byte += SEG_BYTES as u64;
    }

    total
}

fn main() {
    let n: u64 = env::args()
        .nth(1)
        .map(|s| s.parse::<u64>().expect("invalid integer"))
        .unwrap_or(10_000_000);
    println!("n={} pi={}", n, count_primes(n));
}
