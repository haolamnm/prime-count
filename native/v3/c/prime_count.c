#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const uint8_t W30_BIT[30] = {
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8,
    8, 2, 8, 3, 8, 8, 8, 4, 8, 5,
    8, 8, 8, 6, 8, 8, 8, 8, 8, 7
};

static const uint8_t W30_RES[8] = {1, 7, 11, 13, 17, 19, 23, 29};

static const uint8_t W30_LE[30] = {
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3,
    3, 7, 7, 15, 15, 15, 15, 31, 31, 63,
    63, 63, 63, 127, 127, 127, 127, 127, 127, 255
};

static const uint8_t W30_GAPS[8] = {6, 4, 2, 4, 2, 4, 6, 2};

static inline uint64_t isqrt_u64(uint64_t n) {
    if (n < 2) return n;
    unsigned bits = 64U - (unsigned)__builtin_clzll(n);
    uint64_t x = UINT64_C(1) << ((bits + 1U) >> 1);
    for (;;) {
        uint64_t nx = (x + n / x) >> 1;
        if (nx >= x) return x;
        x = nx;
    }
}

static inline uint64_t icbrt_u64(uint64_t n) {
    if (n < 2) return n;
    unsigned bits = 64U - (unsigned)__builtin_clzll(n);
    uint64_t x = UINT64_C(1) << ((bits + 2U) / 3U);
    for (;;) {
        uint64_t x2 = x * x;
        uint64_t nx = (2 * x + n / x2) / 3;
        if (nx >= x) return x;
        x = nx;
    }
}

static uint64_t small_pi(uint64_t n) {
    if (n < 2) return 0;
    if (n == 2) return 1;
    uint64_t lim = (n - 1) >> 1;
    uint64_t n_words = (lim >> 6) + 1;
    uint64_t *bits = (uint64_t *)calloc(n_words, sizeof(uint64_t));
    if (!bits) abort();
    uint64_t r = isqrt_u64(n);
    uint64_t r_lim = (r - 1) >> 1;
    for (uint64_t i = 1; i <= r_lim; i++) {
        if ((bits[i >> 6] & (UINT64_C(1) << (i & 63))) == 0) {
            uint64_t p = (i << 1) + 1;
            for (uint64_t j = (p * p - 1) >> 1; j <= lim; j += p) {
                bits[j >> 6] |= UINT64_C(1) << (j & 63);
            }
        }
    }
    uint64_t full_w = lim >> 6;
    uint64_t comp = 0;
    for (uint64_t k = 0; k < full_w; k++) comp += (uint64_t)__builtin_popcountll(bits[k]);
    uint64_t tail_mask = (UINT64_C(2) << (lim & 63)) - 1;
    comp += (uint64_t)__builtin_popcountll(bits[full_w] & tail_mask);
    free(bits);
    return lim + 1 - comp;
}

typedef struct {
    uint8_t bytes[1001 + 16];
    uint64_t words[126];
    uint16_t pre[126];
} Wheel6;

static void build_wheel6(Wheel6 *w6) {
    memset(w6->bytes, 0xFF, 1001);
    const uint64_t ps[3] = {7, 11, 13};
    for (int pi = 0; pi < 3; pi++) {
        uint64_t p = ps[pi];
        for (uint64_t k = p; k < 30030; k += p << 1) {
            uint8_t bi = W30_BIT[k % 30];
            if (bi < 8) w6->bytes[k / 30] &= (uint8_t)~(1U << bi);
        }
    }
    memcpy(w6->bytes + 1001, w6->bytes, 16);
    uint64_t acc = 0;
    for (uint64_t wi = 0; wi < 126; wi++) {
        uint64_t base = wi << 3;
        uint64_t word = 0;
        uint64_t lim = (base + 8 <= 1001) ? 8 : (1001 - base);
        for (uint64_t j = 0; j < lim; j++) {
            word |= (uint64_t)w6->bytes[base + j] << (j << 3);
        }
        w6->words[wi] = word;
        w6->pre[wi] = (uint16_t)acc;
        acc += (uint64_t)__builtin_popcountll(word);
    }
}

static inline uint64_t phi6(uint64_t x, const Wheel6 *w6) {
    if (x == 0) return 0;
    uint64_t q = x / 30030;
    uint64_t rem = x - q * 30030;
    uint64_t b_idx = rem / 30;
    uint64_t w_idx = b_idx >> 3;
    uint64_t sh = (b_idx & 7) << 3;
    uint64_t mask = ((UINT64_C(1) << sh) - 1) | ((uint64_t)W30_LE[rem - b_idx * 30] << sh);
    return q * 5760 + w6->pre[w_idx] + (uint64_t)__builtin_popcountll(w6->words[w_idx] & mask);
}

static uint32_t *sieve_primes_u32(uint64_t limit, uint64_t *out_count) {
    uint64_t est = limit < 100 ? 32 : (uint64_t)((double)limit / (0.85 * __builtin_log((double)limit))) + 64;
    uint32_t *primes = (uint32_t *)malloc((est + 2) * sizeof(uint32_t));
    if (!primes) abort();
    uint64_t cnt = 0;
    primes[0] = 0;
    if (limit >= 2) primes[++cnt] = 2;
    if (limit >= 3) primes[++cnt] = 3;
    if (limit >= 5) primes[++cnt] = 5;
    if (limit < 7) { *out_count = cnt; return primes; }

    uint64_t r = isqrt_u64(limit);
    uint64_t small_lim = (r - 1) >> 1;
    uint8_t *scomp = (uint8_t *)calloc(small_lim + 1, 1);
    uint32_t *sp = (uint32_t *)malloc((r / 2 + 16) * sizeof(uint32_t));
    uint64_t sp_cnt = 0;
    for (uint64_t i = 1; i <= small_lim; i++) {
        if (!scomp[i]) {
            uint64_t p = (i << 1) + 1;
            if (p >= 7) sp[sp_cnt++] = (uint32_t)p;
            if (p * p <= r) {
                for (uint64_t j = (p * p - 1) >> 1; j <= small_lim; j += p) scomp[j] = 1;
            }
        }
    }
    free(scomp);

    const uint64_t SEG_BYTES = 32768;
    const uint64_t SEG_SPAN = SEG_BYTES * 30;
    uint8_t *seg = (uint8_t *)malloc(SEG_BYTES + 16);
    uint64_t *next_val = (uint64_t *)malloc((sp_cnt + 1) * sizeof(uint64_t));
    uint8_t *next_wi = (uint8_t *)malloc((sp_cnt + 1) * sizeof(uint8_t));
    for (uint64_t i = 0; i < sp_cnt; i++) {
        uint64_t p = sp[i];
        next_val[i] = p * p;
        next_wi[i] = W30_BIT[p % 30];
    }

    for (uint64_t low = 0; low <= limit; low += SEG_SPAN) {
        uint64_t high = low + SEG_SPAN - 1;
        if (high > limit) high = limit;
        uint64_t n_b = (high - low) / 30 + 1;
        memset(seg, 0xFF, n_b);
        if (low == 0) seg[0] &= (uint8_t)~1U;

        for (uint64_t i = 0; i < sp_cnt; i++) {
            uint64_t p = sp[i];
            uint64_t k = next_val[i];
            uint8_t wi = next_wi[i];
            while (k <= high) {
                uint64_t off = k - low;
                seg[off / 30] &= (uint8_t)~(1U << W30_BIT[off % 30]);
                k += p * W30_GAPS[wi];
                wi = (uint8_t)((wi + 1) & 7);
            }
            next_val[i] = k;
            next_wi[i] = wi;
        }

        for (uint64_t bi = 0; bi < n_b; bi++) {
            uint8_t bits = seg[bi];
            uint64_t base = low + bi * 30;
            while (bits) {
                unsigned tz = (unsigned)__builtin_ctz(bits);
                uint64_t val = base + W30_RES[tz];
                if (val <= high) primes[++cnt] = (uint32_t)val;
                bits &= (uint8_t)(bits - 1);
            }
        }
    }

    free(seg);
    free(next_val);
    free(next_wi);
    free(sp);
    *out_count = cnt;
    return primes;
}

static inline void fill_presieve_u64(uint64_t *restrict sieve, uint64_t n_words, uint64_t low_bytes, const Wheel6 *w6) {
    uint64_t src = low_bytes % 1001;
    const uint8_t *restrict wb = w6->bytes;
    for (uint64_t w = 0; w < n_words; w++) {
        uint64_t word;
        memcpy(&word, wb + src, 8);
        sieve[w] = word;
        src += 8;
        if (src >= 1001) src -= 1001;
    }
}

static uint64_t count_seg_range(
    const uint64_t *restrict sieve,
    const uint16_t *restrict blk_cnt,
    uint64_t off
) {
    uint64_t b_idx = off / 30;
    uint64_t w_idx = b_idx >> 3;
    uint64_t blk = w_idx >> 4;
    uint64_t acc = 0;
    for (uint64_t bj = 0; bj < blk; bj++) acc += blk_cnt[bj];
    for (uint64_t wj = blk << 4; wj < w_idx; wj++) acc += (uint64_t)__builtin_popcountll(sieve[wj]);
    uint64_t sh = (b_idx & 7) << 3;
    uint64_t mask = ((UINT64_C(1) << sh) - 1) | ((uint64_t)W30_LE[off - b_idx * 30] << sh);
    return acc + (uint64_t)__builtin_popcountll(sieve[w_idx] & mask);
}

static uint64_t prime_count_dr(uint64_t x) {
    if (x < 100000) return small_pi(x);

    uint64_t x2 = isqrt_u64(x);
    uint64_t x3 = icbrt_u64(x);

    double alpha = 1.5;
    if (x >= UINT64_C(1000000000000000)) alpha = 16.0;
    else if (x >= UINT64_C(100000000000000)) alpha = 12.0;
    else if (x >= UINT64_C(10000000000000)) alpha = 9.0;
    else if (x >= UINT64_C(1000000000000)) alpha = 6.5;
    else if (x >= UINT64_C(100000000000)) alpha = 4.5;
    else if (x >= UINT64_C(10000000000)) alpha = 3.0;
    else if (x >= UINT64_C(1000000000)) alpha = 2.0;

    uint64_t y = (uint64_t)((double)x3 * alpha);
    if (y <= x3) y = x3 + 1;
    if (y < 17) y = 17;
    if (y > x2) y = x2;
    uint64_t z = x / y;

    uint64_t n_primes = 0;
    uint32_t *primes = sieve_primes_u32(x2, &n_primes);
    uint64_t a = 0;
    while (a < n_primes && primes[a + 1] <= y) a++;
    const uint64_t c = 6;
    uint64_t pc = primes[c];

    uint32_t *pi_y = (uint32_t *)malloc((y + 1) * sizeof(uint32_t));
    uint32_t *lpf = (uint32_t *)calloc(y + 1, sizeof(uint32_t));
    int8_t *mu = (int8_t *)malloc((y + 1) * sizeof(int8_t));
    if (!pi_y || !lpf || !mu) abort();

    {
        uint32_t cur = 0;
        for (uint64_t v = 0; v <= y; v++) {
            if (cur < a && primes[cur + 1] == v) cur++;
            pi_y[v] = cur;
            mu[v] = 1;
        }
        lpf[1] = 0xFFFFFFFFU;
        for (uint64_t i = 1; i <= a; i++) {
            uint64_t p = primes[i];
            for (uint64_t m = p; m <= y; m += p) {
                if (lpf[m] == 0) lpf[m] = (uint32_t)p;
                mu[m] = (int8_t)(-mu[m]);
            }
            uint64_t p2 = p * p;
            if (p2 <= y) {
                for (uint64_t m = p2; m <= y; m += p2) mu[m] = 0;
            }
        }
    }

    Wheel6 w6;
    build_wheel6(&w6);

    int64_t s0 = 0;
    for (uint64_t m = 1; m <= y; m++) {
        if (mu[m] != 0 && lpf[m] > pc) {
            s0 += (int64_t)mu[m] * (int64_t)phi6(x / m, &w6);
        }
    }

    int64_t s2_triv = 0;
    int64_t s2_easy = 0;
    uint64_t sq_y = isqrt_u64(y);
    uint64_t b_sq_y = pi_y[sq_y];
    if (b_sq_y < c) b_sq_y = c;

    for (uint64_t b = c + 1; b <= b_sq_y; b++) {
        uint64_t p = primes[b];
        uint64_t xp = x / p;
        uint64_t xp2 = xp / p;
        uint64_t xp3 = xp2 / p;
        uint64_t m_lo = y / p + 1;
        uint64_t m_hi = xp < y ? xp : y;
        uint64_t m_triv_start = xp2 + 1;
        if (m_triv_start < m_lo) m_triv_start = m_lo;
        for (uint64_t m = m_triv_start; m <= m_hi; m++) {
            if (mu[m] != 0 && lpf[m] > p) s2_triv -= mu[m];
        }
        uint64_t m_easy_lo = xp3 + 1;
        if (m_easy_lo < m_lo) m_easy_lo = m_lo;
        uint64_t m_easy_hi = xp2;
        if (m_easy_hi > m_hi) m_easy_hi = m_hi;
        for (uint64_t m = m_easy_lo; m <= m_easy_hi; m++) {
            if (mu[m] != 0 && lpf[m] > p) {
                uint64_t w = xp / m;
                s2_easy -= (int64_t)mu[m] * (int64_t)(pi_y[w] - (b - 1) + 1);
            }
        }
    }

    for (uint64_t b = b_sq_y + 1; b <= a; b++) {
        uint64_t p = primes[b];
        uint64_t xp = x / p;
        uint64_t xp2 = xp / p;
        uint64_t xp3 = xp2 / p;
        uint64_t m_lo = y / p + 1;
        if (m_lo <= p) m_lo = p + 1;
        uint64_t m_hi = xp < y ? xp : y;
        if (m_lo > m_hi) continue;

        uint64_t t_lo = xp2 + 1;
        if (t_lo < m_lo) t_lo = m_lo;
        if (t_lo <= m_hi) {
            s2_triv += (int64_t)(pi_y[m_hi] - pi_y[t_lo - 1]);
        }

        uint64_t e_lo = xp / (y + 1) + 1;
        uint64_t e_lo2 = xp3 + 1;
        if (e_lo2 > e_lo) e_lo = e_lo2;
        if (e_lo < m_lo) e_lo = m_lo;
        uint64_t e_hi = xp2;
        if (e_hi > m_hi) e_hi = m_hi;
        if (e_lo <= e_hi) {
            uint64_t qi_start = pi_y[e_lo - 1] + 1;
            uint64_t qi_end = pi_y[e_hi];
            for (uint64_t qi = qi_start; qi <= qi_end; qi++) {
                uint64_t w = xp / primes[qi];
                s2_easy += (int64_t)(pi_y[w] - b + 2);
            }
        }
    }

    uint64_t b_hard_max = a;
    while (b_hard_max > c && (uint64_t)primes[b_hard_max] * (uint64_t)primes[b_hard_max] > z) {
        b_hard_max--;
    }

    int64_t s2_hard = 0;
    if (b_hard_max > c) {
        const uint64_t SEG_WORDS = 1024;
        const uint64_t SEG_SPAN = SEG_WORDS * 240;
        uint64_t *sieve = (uint64_t *)malloc(SEG_WORDS * sizeof(uint64_t));
        uint16_t *blk_cnt = (uint16_t *)malloc((SEG_WORDS >> 4) * sizeof(uint16_t));
        uint64_t *phi_prev = (uint64_t *)calloc(b_hard_max + 1, sizeof(uint64_t));
        uint64_t *next_val = (uint64_t *)malloc((b_hard_max + 1) * sizeof(uint64_t));
        uint8_t *next_wi = (uint8_t *)malloc((b_hard_max + 1) * sizeof(uint8_t));
        if (!sieve || !blk_cnt || !phi_prev || !next_val || !next_wi) abort();

        for (uint64_t b = c + 1; b <= b_hard_max; b++) {
            uint64_t p = primes[b];
            next_val[b] = p;
            next_wi[b] = 0;
        }

        for (uint64_t low = 0; low <= z; low += SEG_SPAN) {
            uint64_t high = low + SEG_SPAN;
            if (high > z + 1) high = z + 1;
            uint64_t n_b = (high - 1 - low) / 30 + 1;
            uint64_t n_w = (n_b + 7) >> 3;
            fill_presieve_u64(sieve, n_w, low / 30, &w6);
            uint64_t tail_rem = (high - 1 - low) % 30;
            uint64_t last_b = (high - 1 - low) / 30;
            uint64_t last_w = last_b >> 3;
            uint64_t last_sh = (last_b & 7) << 3;
            uint64_t valid_mask = ((UINT64_C(1) << last_sh) - 1) | ((uint64_t)W30_LE[tail_rem] << last_sh);
            sieve[last_w] &= valid_mask;

            uint64_t n_blks = (n_w + 15) >> 4;
            memset(blk_cnt, 0, n_blks * sizeof(uint16_t));
            uint64_t seg_live = 0;
            for (uint64_t w = 0; w < n_w; w++) {
                uint64_t pc_w = (uint64_t)__builtin_popcountll(sieve[w]);
                blk_cnt[w >> 4] += (uint16_t)pc_w;
                seg_live += pc_w;
            }

            for (uint64_t b = c + 1; b <= b_hard_max; b++) {
                uint64_t p = primes[b];
                uint64_t p2 = p * p;

                if (p2 < high) {
                    uint64_t xp = x / p;
                    uint64_t m_lo = y / p + 1;
                    uint64_t m_lo_seg = xp / high + 1;
                    if (m_lo_seg > m_lo) m_lo = m_lo_seg;

                    uint64_t m_hi = xp / p2;
                    if (m_hi > y) m_hi = y;
                    if (low > 0) {
                        uint64_t m_hi_seg = xp / low;
                        if (m_hi_seg < m_hi) m_hi = m_hi_seg;
                    }

                    if (m_lo <= m_hi) {
                        if (b > b_sq_y) {
                            uint64_t start_m = m_lo > p ? m_lo : (p + 1);
                            if (start_m <= m_hi) {
                                uint64_t qi_s = pi_y[start_m - 1] + 1;
                                uint64_t qi_e = pi_y[m_hi];
                                for (uint64_t qi = qi_s; qi <= qi_e; qi++) {
                                    uint64_t w = xp / primes[qi];
                                    uint64_t phi_v = phi_prev[b] + count_seg_range(sieve, blk_cnt, w - low);
                                    s2_hard += (int64_t)phi_v;
                                }
                            }
                        } else {
                            for (uint64_t m = m_lo; m <= m_hi; m++) {
                                if (mu[m] != 0 && lpf[m] > p) {
                                    uint64_t w = xp / m;
                                    uint64_t phi_v = phi_prev[b] + count_seg_range(sieve, blk_cnt, w - low);
                                    s2_hard -= (int64_t)mu[m] * (int64_t)phi_v;
                                }
                            }
                        }
                    }
                }

                phi_prev[b] += seg_live;

                uint64_t k = next_val[b];
                uint8_t wi = next_wi[b];
                while (k < high) {
                    uint64_t off = k - low;
                    uint64_t b_idx = off / 30;
                    uint64_t w_idx = b_idx >> 3;
                    uint64_t bit = UINT64_C(1) << (((b_idx & 7) << 3) + W30_BIT[off - b_idx * 30]);
                    if (sieve[w_idx] & bit) {
                        sieve[w_idx] ^= bit;
                        blk_cnt[w_idx >> 4]--;
                        seg_live--;
                    }
                    k += p * W30_GAPS[wi];
                    wi = (uint8_t)((wi + 1) & 7);
                }
                next_val[b] = k;
                next_wi[b] = wi;
            }
        }

        free(sieve);
        free(blk_cnt);
        free(phi_prev);
        free(next_val);
        free(next_wi);
    }

    int64_t p2_sum = 0;
    {
        uint64_t z_sq = isqrt_u64(z);
        uint64_t sp_cnt = 0;
        while (sp_cnt < n_primes && primes[sp_cnt + 1] <= z_sq) sp_cnt++;

        const uint64_t SEG_WORDS = 4096;
        const uint64_t SEG_SPAN = SEG_WORDS * 240;
        uint64_t *sieve = (uint64_t *)malloc(SEG_WORDS * sizeof(uint64_t));
        uint32_t *word_pre = (uint32_t *)malloc((SEG_WORDS + 1) * sizeof(uint32_t));
        uint64_t *next_val = (uint64_t *)malloc((sp_cnt + 2) * sizeof(uint64_t));
        uint8_t *next_wi = (uint8_t *)malloc((sp_cnt + 2) * sizeof(uint8_t));
        uint32_t *easy_q = (uint32_t *)malloc((a + 2) * sizeof(uint32_t));
        if (!sieve || !word_pre || !next_val || !next_wi || !easy_q) abort();

        for (uint64_t i = c + 1; i <= sp_cnt; i++) {
            uint64_t p = primes[i];
            next_val[i] = p * p;
            next_wi[i] = W30_BIT[p % 30];
        }

        uint64_t p2_idx = n_primes;
        while (p2_idx > a && x / primes[p2_idx] <= y) {
            p2_sum += (int64_t)pi_y[x / primes[p2_idx]] - (int64_t)(p2_idx - 1);
            p2_idx--;
        }

        for (uint64_t b = b_sq_y + 1; b <= a; b++) {
            uint64_t p = primes[b];
            uint64_t xp = x / p;
            uint64_t max_q = xp / (y + 1);
            if (max_q > y) max_q = y;
            easy_q[b] = max_q > p ? pi_y[max_q] : 0;
        }

        uint64_t pi_base = 6;
        for (uint64_t low = 0; low <= z; low += SEG_SPAN) {
            uint64_t high = low + SEG_SPAN;
            if (high > z + 1) high = z + 1;
            uint64_t n_b = (high - 1 - low) / 30 + 1;
            uint64_t n_w = (n_b + 7) >> 3;
            fill_presieve_u64(sieve, n_w, low / 30, &w6);
            if (low == 0) sieve[0] &= ~UINT64_C(1);

            uint64_t tail_rem = (high - 1 - low) % 30;
            uint64_t last_b = (high - 1 - low) / 30;
            uint64_t last_w = last_b >> 3;
            uint64_t last_sh = (last_b & 7) << 3;
            uint64_t valid_mask = ((UINT64_C(1) << last_sh) - 1) | ((uint64_t)W30_LE[tail_rem] << last_sh);
            sieve[last_w] &= valid_mask;

            for (uint64_t i = c + 1; i <= sp_cnt; i++) {
                uint64_t p = primes[i];
                uint64_t k = next_val[i];
                if (k >= high) continue;
                uint8_t wi = next_wi[i];
                while (k < high) {
                    uint64_t off = k - low;
                    uint64_t b_idx = off / 30;
                    sieve[b_idx >> 3] &= ~(UINT64_C(1) << (((b_idx & 7) << 3) + W30_BIT[off - b_idx * 30]));
                    k += p * W30_GAPS[wi];
                    wi = (uint8_t)((wi + 1) & 7);
                }
                next_val[i] = k;
                next_wi[i] = wi;
            }

            uint32_t acc = 0;
            for (uint64_t w = 0; w < n_w; w++) {
                word_pre[w] = acc;
                acc += (uint32_t)__builtin_popcountll(sieve[w]);
            }

            if (high > y + 1) {
                while (p2_idx > a) {
                    uint64_t w = x / primes[p2_idx];
                    if (w >= high) break;
                    if (w >= low) {
                        uint64_t off = w - low;
                        uint64_t b_idx = off / 30;
                        uint64_t w_idx = b_idx >> 3;
                        uint64_t sh = (b_idx & 7) << 3;
                        uint64_t mask = ((UINT64_C(1) << sh) - 1) | ((uint64_t)W30_LE[off - b_idx * 30] << sh);
                        uint64_t pi_w = pi_base + word_pre[w_idx] + (uint64_t)__builtin_popcountll(sieve[w_idx] & mask);
                        p2_sum += (int64_t)pi_w - (int64_t)(p2_idx - 1);
                    }
                    p2_idx--;
                }

                for (uint64_t b = b_sq_y + 1; b <= a; b++) {
                    uint32_t qi = easy_q[b];
                    if (qi <= b) continue;
                    uint64_t p = primes[b];
                    uint64_t p2 = p * p;
                    if (p2 <= low) continue;
                    uint64_t xp = x / p;
                    uint64_t m_lo = y / p + 1;
                    while (qi > b) {
                        uint64_t q = primes[qi];
                        if (q < m_lo) { qi = 0; break; }
                        uint64_t w = xp / q;
                        if (w >= high) break;
                        if (w >= p2) { qi = 0; break; }
                        if (w >= low && w > y) {
                            uint64_t off = w - low;
                            uint64_t b_idx = off / 30;
                            uint64_t w_idx = b_idx >> 3;
                            uint64_t sh = (b_idx & 7) << 3;
                            uint64_t mask = ((UINT64_C(1) << sh) - 1) | ((uint64_t)W30_LE[off - b_idx * 30] << sh);
                            uint64_t pi_w = pi_base + word_pre[w_idx] + (uint64_t)__builtin_popcountll(sieve[w_idx] & mask);
                            s2_easy += (int64_t)(pi_w - b + 2);
                        }
                        qi--;
                    }
                    easy_q[b] = qi;
                }
            }

            pi_base += acc;
        }

        free(sieve);
        free(word_pre);
        free(next_val);
        free(next_wi);
        free(easy_q);
    }

    free(primes);
    free(pi_y);
    free(lpf);
    free(mu);

    return (uint64_t)(s0 + s2_triv + s2_easy + s2_hard + (int64_t)a - 1 - p2_sum);
}

int main(int argc, char **argv) {
    uint64_t n = 10000000ULL;
    if (argc > 1) {
        char *end = NULL;
        n = strtoull(argv[1], &end, 10);
        if (!end || *end != '\0') return 2;
    }
    uint64_t res = prime_count_dr(n);
    printf("n=%llu pi=%llu\n", (unsigned long long)n, (unsigned long long)res);
    return 0;
}
