#include <stdint.h>

#define MAGIC_30 UINT64_C(143165577)
#define MAGIC_2310 UINT64_C(14874346)
#define MAGIC_64_POW35 UINT64_C(34359738368)

static inline uint32_t isqrt_u32(uint32_t n) {
    if (n < 2U) return n;
    uint32_t r = 1U << ((32U - (uint32_t)__builtin_clz(n) + 1U) >> 1);
    for (;;) {
        uint32_t nr = (r + n / r) >> 1;
        if (nr >= r) return r;
        r = nr;
    }
}

static inline uint64_t icbrt_u64(uint64_t n) {
    uint64_t lo = 0, hi = 256;
    while (hi * hi * hi <= n) hi <<= 1;
    while (lo + 1 < hi) {
        uint64_t mid = (lo + hi) >> 1;
        if (mid * mid * mid <= n) lo = mid;
        else hi = mid;
    }
    return lo;
}

__attribute__((export_name("solve")))
int64_t solve(int64_t n_in) {
    if (n_in < 2) return 0;
    if (n_in == 2) return 1;
    uint64_t n = (uint64_t)n_in;
    uint32_t n32 = (uint32_t)n;

    if (n < 16384U) {
        uint64_t lim = (n - 1U) >> 1;
        uint64_t bits[128] = {0};
        uint64_t r = isqrt_u32(n32);
        uint64_t r_lim = (r - 1U) >> 1;
        for (uint64_t i = 1; i <= r_lim; i++) {
            if ((bits[i >> 6] & (UINT64_C(1) << (i & 63))) == 0) {
                uint64_t p = (i << 1) + 1U;
                for (uint64_t j = (p * p - 1U) >> 1; j <= lim; j += p) {
                    bits[j >> 6] |= UINT64_C(1) << (j & 63);
                }
            }
        }
        uint64_t full_w = lim >> 6;
        uint64_t comp = 0;
        for (uint64_t k = 0; k < full_w; k++) comp += (uint64_t)__builtin_popcountll(bits[k]);
        uint64_t tail_mask = (UINT64_C(2) << (lim & 63)) - 1U;
        comp += (uint64_t)__builtin_popcountll(bits[full_w] & tail_mask);
        return (int64_t)(lim + 1U - comp);
    }

    static const uint8_t w30_bit[32] = {
        8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
        8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
    };
    static const uint8_t w30_le[32] = {
        0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
        15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
    };

    uint32_t sq32 = isqrt_u32(n32);
    uint64_t sq = sq32;
    uint64_t r3 = icbrt_u64(n);
    uint64_t y = r3 + (r3 >> 1);
    if (y < r3 + 1) y = r3 + 1;
    if (y > 322) y = 322;
    if (y > sq) y = sq;

    uint16_t primes[512];
    uint64_t comp_sq[64] = {0};
    uint64_t b = 1;
    primes[1] = 2;
    uint64_t odd_lim = (sq - 1U) >> 1;
    uint64_t sq_sq = isqrt_u32(sq32);
    for (uint64_t i = 1; i <= odd_lim; i++) {
        if ((comp_sq[i >> 6] & (UINT64_C(1) << (i & 63))) == 0) {
            uint64_t p = (i << 1) + 1U;
            primes[++b] = (uint16_t)p;
            if (p <= sq_sq) {
                for (uint64_t j = (p * p - 1U) >> 1; j <= odd_lim; j += p) {
                    comp_sq[j >> 6] |= UINT64_C(1) << (j & 63);
                }
            }
        }
    }

    uint64_t a = 0;
    while (a < b && primes[a + 1] <= y) a++;

    uint8_t w5_bytes[256];
    for (uint64_t k = 0; k < 77; k++) w5_bytes[k] = 255U;
    for (uint64_t k = 7; k < 2310; k += 14) {
        uint64_t q30 = (k * MAGIC_30) >> 32;
        uint64_t bi = w30_bit[k - q30 * 30];
        if (bi < 8) w5_bytes[q30] &= (uint8_t)~(1U << bi);
    }
    for (uint64_t k = 11; k < 2310; k += 22) {
        uint64_t q30 = (k * MAGIC_30) >> 32;
        uint64_t bi = w30_bit[k - q30 * 30];
        if (bi < 8) w5_bytes[q30] &= (uint8_t)~(1U << bi);
    }
    for (uint64_t k = 0; k < 77; k++) w5_bytes[k + 77] = w5_bytes[k];

    uint64_t w5_words[16];
    uint16_t w5_pre[16];
    uint64_t acc5 = 0;
    for (uint64_t wi = 0; wi < 10; wi++) {
        uint64_t base = wi << 3;
        uint64_t word = 0;
        uint64_t lim_b = (wi == 9) ? 5 : 8;
        for (uint64_t j = 0; j < lim_b; j++) word |= (uint64_t)w5_bytes[base + j] << (j << 3);
        w5_words[wi] = word;
        w5_pre[wi] = (uint16_t)acc5;
        acc5 += (uint64_t)__builtin_popcountll(word);
    }

    uint64_t recip35[128];
    uint32_t pq[128];
    int64_t s1 = 0;
    {
        uint64_t q2310 = (n * MAGIC_2310) >> 35;
        uint64_t rem = n - q2310 * 2310;
        uint64_t b_idx = (rem * MAGIC_30) >> 32;
        uint64_t w_idx = b_idx >> 3;
        uint64_t sh = (b_idx & 7) << 3;
        uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[rem - b_idx * 30] << sh);
        s1 = (int64_t)(q2310 * 480 + w5_pre[w_idx] + (uint64_t)__builtin_popcountll(w5_words[w_idx] & mask));
    }
    for (uint64_t ri = 6; ri <= a; ri++) {
        uint64_t p = primes[ri];
        uint64_t inv_p = (MAGIC_64_POW35 + p - 1U) / p;
        recip35[ri] = inv_p;
        uint64_t qm = (n * inv_p) >> 35;
        pq[ri] = (uint32_t)qm;
        uint64_t q2310 = (qm * MAGIC_2310) >> 35;
        uint64_t rem = qm - q2310 * 2310;
        uint64_t b_idx = (rem * MAGIC_30) >> 32;
        uint64_t w_idx = b_idx >> 3;
        uint64_t sh = (b_idx & 7) << 3;
        uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[rem - b_idx * 30] << sh);
        s1 -= (int64_t)(q2310 * 480 + w5_pre[w_idx] + (uint64_t)__builtin_popcountll(w5_words[w_idx] & mask));
    }
    static const uint32_t semi[3] = {221U, 247U, 299U};
    for (uint64_t smi = 0; smi < 3; smi++) {
        if (semi[smi] <= y) {
            uint64_t qm = n32 / semi[smi];
            uint64_t q2310 = (qm * MAGIC_2310) >> 35;
            uint64_t rem = qm - q2310 * 2310;
            uint64_t b_idx = (rem * MAGIC_30) >> 32;
            uint64_t w_idx = b_idx >> 3;
            uint64_t sh = (b_idx & 7) << 3;
            uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[rem - b_idx * 30] << sh);
            s1 += (int64_t)(q2310 * 480 + w5_pre[w_idx] + (uint64_t)__builtin_popcountll(w5_words[w_idx] & mask));
        }
    }

    uint64_t max_xm = n32 / (uint32_t)(y + 1);
    uint64_t n_bytes = ((max_xm * MAGIC_30) >> 32) + 1;
    uint64_t n_words = (n_bytes + 7) >> 3;
    uint64_t sieve[256];
    uint16_t blk_cnt[32] = {0};
    uint64_t src_b = 0;
    for (uint64_t w_pos = 0; w_pos < n_words; w_pos++) {
        uint64_t word = (uint64_t)w5_bytes[src_b]
            | ((uint64_t)w5_bytes[src_b + 1] << 8)
            | ((uint64_t)w5_bytes[src_b + 2] << 16)
            | ((uint64_t)w5_bytes[src_b + 3] << 24)
            | ((uint64_t)w5_bytes[src_b + 4] << 32)
            | ((uint64_t)w5_bytes[src_b + 5] << 40)
            | ((uint64_t)w5_bytes[src_b + 6] << 48)
            | ((uint64_t)w5_bytes[src_b + 7] << 56);
        src_b += 8;
        if (src_b >= 77) src_b -= 77;
        sieve[w_pos] = word;
        blk_cnt[w_pos >> 3] += (uint16_t)__builtin_popcountll(word);
    }

    int64_t s2 = 0;
    for (uint64_t si = 6; si <= a; si++) {
        uint64_t p = primes[si];
        uint64_t p2 = p * p;
        if (p2 > max_xm) break;
        uint64_t inv_p = recip35[si];
        uint64_t m_lo = ((y * inv_p) >> 35) + 1;
        uint64_t qi = si + 1;
        while (qi <= a && primes[qi] < m_lo) qi++;
        for (; qi <= a; qi++) {
            uint64_t xm = ((uint64_t)pq[qi] * inv_p) >> 35;
            if (xm < p2) break;
            uint64_t b_idx = (xm * MAGIC_30) >> 32;
            uint64_t w_idx = b_idx >> 3;
            uint64_t blk = w_idx >> 3;
            uint64_t acc = 0;
            for (uint64_t bj = 0; bj < blk; bj++) acc += blk_cnt[bj];
            for (uint64_t wj = blk << 3; wj < w_idx; wj++) acc += (uint64_t)__builtin_popcountll(sieve[wj]);
            uint64_t sh = (b_idx & 7) << 3;
            uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[xm - b_idx * 30] << sh);
            acc += (uint64_t)__builtin_popcountll(sieve[w_idx] & mask);
            s2 += (int64_t)(acc - (si - 6));
        }

        uint64_t step2 = p << 1;
        uint64_t sb = (step2 * MAGIC_30) >> 32;
        uint64_t sr = step2 - sb * 30;
        uint64_t cb = (p2 * MAGIC_30) >> 32;
        uint64_t cr = p2 - cb * 30;
        for (uint64_t k = p2; k <= max_xm; k += step2) {
            uint64_t bit_r = w30_bit[cr];
            if (bit_r < 8) {
                uint64_t w_idx = cb >> 3;
                uint64_t mask = UINT64_C(1) << (((cb & 7) << 3) + bit_r);
                if (sieve[w_idx] & mask) {
                    sieve[w_idx] ^= mask;
                    blk_cnt[w_idx >> 3]--;
                }
            }
            cb += sb;
            cr += sr;
            if (cr >= 30) { cr -= 30; cb++; }
        }
    }

    uint16_t word_pre[256];
    uint64_t w_acc = 0;
    for (uint64_t wp = 0; wp < n_words; wp++) {
        word_pre[wp] = (uint16_t)w_acc;
        w_acc += (uint64_t)__builtin_popcountll(sieve[wp]);
    }

    for (uint64_t ei = 6; ei <= a; ei++) {
        uint64_t p = primes[ei];
        uint64_t p2 = p * p;
        uint64_t inv_p = recip35[ei];
        uint64_t m_lo = ((y * inv_p) >> 35) + 1;
        uint64_t q_triv = ((uint64_t)pq[ei] * inv_p) >> 35;
        uint64_t lo_triv = q_triv > p ? q_triv : p;
        if (m_lo - 1 > lo_triv) lo_triv = m_lo - 1;
        uint64_t qi = a;
        if (lo_triv < y) {
            uint64_t b_t = (lo_triv * MAGIC_30) >> 32;
            uint64_t w_t = b_t >> 3;
            uint64_t sh_t = (b_t & 7) << 3;
            uint64_t mk_t = ((UINT64_C(1) << sh_t) - 1U) | ((uint64_t)w30_le[lo_triv - b_t * 30] << sh_t);
            uint64_t pi_t = word_pre[w_t] + (uint64_t)__builtin_popcountll(sieve[w_t] & mk_t) + 4;
            s2 += (int64_t)(a - pi_t);
            qi = pi_t;
        }
        for (; qi > ei; qi--) {
            if (primes[qi] < m_lo) break;
            uint64_t xm = ((uint64_t)pq[qi] * inv_p) >> 35;
            if (xm >= p2) break;
            uint64_t b_idx = (xm * MAGIC_30) >> 32;
            uint64_t w_idx = b_idx >> 3;
            uint64_t sh = (b_idx & 7) << 3;
            uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[xm - b_idx * 30] << sh);
            uint64_t pi_xm = word_pre[w_idx] + (uint64_t)__builtin_popcountll(sieve[w_idx] & mask) + 4;
            s2 += (int64_t)(pi_xm - ei + 2);
        }
    }

    int64_t p2_sum = 0;
    for (uint64_t pi = a + 1; pi <= b; pi++) {
        uint64_t q = n32 / primes[pi];
        uint64_t b_idx = (q * MAGIC_30) >> 32;
        uint64_t w_idx = b_idx >> 3;
        uint64_t sh = (b_idx & 7) << 3;
        uint64_t mask = ((UINT64_C(1) << sh) - 1U) | ((uint64_t)w30_le[q - b_idx * 30] << sh);
        uint64_t pi_q = word_pre[w_idx] + (uint64_t)__builtin_popcountll(sieve[w_idx] & mask) + 4;
        p2_sum += (int64_t)(pi_q - (pi - 1));
    }

    return s1 + s2 + (int64_t)a - 1 - p2_sum;
}
