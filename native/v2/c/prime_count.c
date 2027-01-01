#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define M6 30030u
#define M6_HALF 15015u
#define PHI6 5760u
#define PAT_LEN 1001u
#define HALF_WORDS 63u
#define BLK_WORDS 16u
#define BLK_SHIFT 4u

static const uint64_t WHEEL_RES[8] = { 1, 7, 11, 13, 17, 19, 23, 29 };
static const uint8_t W30_BIT[32] = {
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8
};
static const uint8_t W30_LE[32] = {
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255
};

typedef struct {
    const uint64_t *primes;
    size_t a_pi;
    uint64_t n;
    uint64_t y;
    const uint64_t *w6_words;
    const uint16_t *w6_pre;
    uint64_t *words;
    uint32_t *bit;
    size_t n_blocks;
    size_t n_bytes;
} Ctx;

static uint64_t isqrt_u64(uint64_t n) {
    if (n < 2) {
        return n;
    }
    uint64_t r = 1ULL << ((64u - (unsigned)__builtin_clzll(n) + 1u) >> 1);
    for (;;) {
        uint64_t nr = (r + n / r) >> 1;
        if (nr >= r) {
            return r;
        }
        r = nr;
    }
}

static uint64_t icbrt_u64(uint64_t n) {
    if (n < 8) {
        return n > 0 ? 1u : 0u;
    }
    uint64_t lo = 0;
    uint64_t hi = 1;
    while (hi <= 2642245ULL && hi * hi * hi <= n) {
        lo = hi;
        hi <<= 1;
    }
    if (hi > 2642246ULL) {
        hi = 2642246ULL;
    }
    while (lo + 1u < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        if (mid <= 2642245ULL && mid * mid * mid <= n) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static uint64_t small_pi_odd(uint64_t n) {
    if (n < 2u) {
        return 0u;
    }
    if (n == 2u) {
        return 1u;
    }
    size_t lim = (size_t)((n - 1u) >> 1);
    uint8_t *sieve = (uint8_t *)malloc(lim + 1u);
    memset(sieve, 1, lim + 1u);
    uint64_t r = isqrt_u64(n);
    size_t r_lim = (size_t)((r - 1u) >> 1);
    for (size_t i = 1; i <= r_lim; i++) {
        if (sieve[i]) {
            size_t p = (i << 1) + 1u;
            size_t start = (p * p - 1u) >> 1;
            for (size_t j = start; j <= lim; j += p) {
                sieve[j] = 0;
            }
        }
    }
    uint64_t total = 0;
    for (size_t i = 0; i <= lim; i++) {
        total += sieve[i];
    }
    free(sieve);
    return total;
}

static size_t primes_up_to(uint64_t limit, uint64_t **out) {
    if (limit < 2u) {
        uint64_t *primes = (uint64_t *)malloc(sizeof(uint64_t));
        primes[0] = 0;
        *out = primes;
        return 0;
    }
    size_t odd_lim = (size_t)((limit - 1u) >> 1);
    uint8_t *sieve = (uint8_t *)malloc(odd_lim + 1u);
    memset(sieve, 1, odd_lim + 1u);
    uint64_t r = isqrt_u64(limit);
    size_t r_lim = (size_t)((r - 1u) >> 1);
    for (size_t i = 1; i <= r_lim; i++) {
        if (sieve[i]) {
            size_t p = (i << 1) + 1u;
            size_t start = (p * p - 1u) >> 1;
            for (size_t j = start; j <= odd_lim; j += p) {
                sieve[j] = 0;
            }
        }
    }
    size_t count = 1u;
    for (size_t i = 1; i <= odd_lim; i++) {
        count += sieve[i];
    }
    uint64_t *primes = (uint64_t *)malloc((count + 1u) * sizeof(uint64_t));
    primes[0] = 0;
    primes[1] = 2u;
    size_t k = 2u;
    for (size_t i = 1; i <= odd_lim; i++) {
        if (sieve[i]) {
            primes[k++] = (uint64_t)((i << 1) + 1u);
        }
    }
    free(sieve);
    *out = primes;
    return count;
}

static size_t bisect_right(const uint64_t *primes, size_t len, uint64_t x) {
    size_t lo = 1u;
    size_t hi = len + 1u;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (primes[mid] <= x) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return lo - 1u;
}

static void build_m6_tables(uint8_t pat_doubled[PAT_LEN * 2u], uint64_t w6_words[HALF_WORDS], uint16_t w6_pre[HALF_WORDS]) {
    uint8_t pat[PAT_LEN];
    memset(pat, 0xFF, PAT_LEN);
    static const uint64_t small[3] = { 7, 11, 13 };
    for (size_t s = 0; s < 3; s++) {
        uint64_t p = small[s];
        uint64_t step = p << 1;
        for (uint64_t k = p; k < M6; k += step) {
            uint8_t bit = W30_BIT[k % 30u];
            if (bit < 8u) {
                pat[k / 30u] &= (uint8_t)(0xFFu ^ (1u << bit));
            }
        }
    }
    memcpy(pat_doubled, pat, PAT_LEN);
    memcpy(pat_doubled + PAT_LEN, pat, PAT_LEN);
    uint64_t acc = 0;
    for (size_t wi = 0; wi < HALF_WORDS; wi++) {
        size_t base = wi << 3;
        uint64_t word = 0;
        for (size_t bi = 0; bi < 8u; bi++) {
            size_t idx = base + bi;
            if (idx < 501u) {
                word |= ((uint64_t)pat[idx]) << (bi << 3);
            }
        }
        w6_words[wi] = word;
        w6_pre[wi] = (uint16_t)acc;
        acc += (uint64_t)__builtin_popcountll(word);
    }
}

static uint64_t phi6_half(uint64_t r, const uint64_t w6_words[HALF_WORDS], const uint16_t w6_pre[HALF_WORDS]) {
    uint64_t b = r / 30u;
    uint64_t rem = r - b * 30u;
    size_t w = (size_t)(b >> 3);
    unsigned sh = (unsigned)((b & 7u) << 3);
    uint64_t mask = ((1ULL << sh) - 1u) | (((uint64_t)W30_LE[rem]) << sh);
    return (uint64_t)w6_pre[w] + (uint64_t)__builtin_popcountll(w6_words[w] & mask);
}

static uint64_t phi6(uint64_t x, const uint64_t w6_words[HALF_WORDS], const uint16_t w6_pre[HALF_WORDS]) {
    uint64_t q = x / M6;
    uint64_t r = x - q * M6;
    if (r <= M6_HALF) {
        return q * PHI6 + phi6_half(r, w6_words, w6_pre);
    }
    return q * PHI6 + (PHI6 - phi6_half(M6 - 1u - r, w6_words, w6_pre));
}

static uint64_t bit_prefix(uint64_t x, const uint64_t *words, const uint32_t *word_pre) {
    uint64_t b = x / 30u;
    uint64_t rem = x - b * 30u;
    size_t w = (size_t)(b >> 3);
    unsigned sh = (unsigned)((b & 7u) << 3);
    uint64_t mask = ((1ULL << sh) - 1u) | (((uint64_t)W30_LE[rem]) << sh);
    return (uint64_t)word_pre[w] + (uint64_t)__builtin_popcountll(words[w] & mask);
}

static uint64_t bit_prefix_bit(uint64_t x, const uint64_t *words, const uint32_t *bit) {
    uint64_t b = x / 30u;
    uint64_t rem = x - b * 30u;
    size_t w = (size_t)(b >> 3);
    size_t blk = w >> BLK_SHIFT;
    uint64_t acc = 0;
    for (size_t idx = blk; idx > 0; idx -= idx & (0u - idx)) {
        acc += (uint64_t)bit[idx];
    }
    size_t start = blk << BLK_SHIFT;
    for (size_t wi = start; wi < w; wi++) {
        acc += (uint64_t)__builtin_popcountll(words[wi]);
    }
    unsigned sh = (unsigned)((b & 7u) << 3);
    uint64_t mask = ((1ULL << sh) - 1u) | (((uint64_t)W30_LE[rem]) << sh);
    return acc + (uint64_t)__builtin_popcountll(words[w] & mask);
}

static void clear_bit_fenwick(size_t b_idx, unsigned bit_r, uint64_t *words, uint32_t *bit, size_t n_blocks) {
    size_t wi = b_idx >> 3;
    unsigned bpos = (unsigned)(((b_idx & 7u) << 3) + bit_r);
    uint64_t bm = 1ULL << bpos;
    uint64_t cur = words[wi];
    if ((cur & bm) != 0) {
        words[wi] = cur ^ bm;
        for (size_t t = (wi >> BLK_SHIFT) + 1u; t <= n_blocks; t += t & (0u - t)) {
            bit[t] -= 1u;
        }
    }
}

static void clear_prime(uint64_t p, uint64_t *words, uint32_t *bit, size_t n_blocks, size_t n_bytes) {
    size_t pb = (size_t)(p / 30u);
    if (pb < n_bytes) {
        clear_bit_fenwick(pb, W30_BIT[p - (uint64_t)pb * 30u], words, bit, n_blocks);
    }
    uint64_t base = (uint64_t)pb * 30u;
    for (size_t j = 0; j < 8u; j++) {
        uint64_t k = base + WHEEL_RES[j];
        if (k < p) {
            k += 30u;
        }
        uint64_t first = k * p;
        size_t b_idx = (size_t)(first / 30u);
        unsigned bit_r = W30_BIT[first - (uint64_t)b_idx * 30u];
        while (b_idx < n_bytes) {
            clear_bit_fenwick(b_idx, bit_r, words, bit, n_blocks);
            b_idx += (size_t)p;
        }
    }
}

static void clear_prime_fast(uint64_t p, uint64_t *words, size_t n_bytes) {
    size_t pb = (size_t)(p / 30u);
    if (pb < n_bytes) {
        size_t wi = pb >> 3;
        unsigned bpos = (unsigned)(((pb & 7u) << 3) + W30_BIT[p - (uint64_t)pb * 30u]);
        words[wi] &= ~(1ULL << bpos);
    }
    uint64_t base = (uint64_t)pb * 30u;
    for (size_t j = 0; j < 8u; j++) {
        uint64_t k = base + WHEEL_RES[j];
        if (k < p) {
            k += 30u;
        }
        uint64_t first = k * p;
        size_t b_idx = (size_t)(first / 30u);
        unsigned bit_r = W30_BIT[first - (uint64_t)b_idx * 30u];
        while (b_idx < n_bytes) {
            size_t wi = b_idx >> 3;
            unsigned bpos = (unsigned)(((b_idx & 7u) << 3) + bit_r);
            words[wi] &= ~(1ULL << bpos);
            b_idx += (size_t)p;
        }
    }
}

static int64_t s1_dfs(const Ctx *ctx, uint64_t m, int64_t mu, size_t start_i) {
    int64_t acc = 0;
    for (size_t i = start_i; i <= ctx->a_pi; i++) {
        uint64_t p = ctx->primes[i];
        uint64_t nm = m * p;
        if (nm > ctx->y) {
            break;
        }
        int64_t nmu = -mu;
        acc += nmu * (int64_t)phi6(ctx->n / nm, ctx->w6_words, ctx->w6_pre);
        if (nm * p <= ctx->y) {
            acc += s1_dfs(ctx, nm, nmu, i + 1u);
        }
    }
    return acc;
}

static int64_t s2_dfs(const Ctx *ctx, uint64_t p, uint64_t p2, uint64_t m, int64_t mu, size_t next_idx) {
    int64_t acc = 0;
    for (size_t j = next_idx; j <= ctx->a_pi; j++) {
        uint64_t q = ctx->primes[j];
        uint64_t nm = m * q;
        if (nm > ctx->y) {
            break;
        }
        int64_t nmu = -mu;
        if (nm * p > ctx->y) {
            uint64_t x = ctx->n / (nm * p);
            if (x >= p2) {
                acc += nmu * (int64_t)bit_prefix_bit(x, ctx->words, ctx->bit);
            }
        }
        if (nm * q <= ctx->y) {
            acc += s2_dfs(ctx, p, p2, nm, nmu, j + 1u);
        }
    }
    return acc;
}

static uint64_t count_primes(uint64_t n) {
    if (n < 16384u) {
        return small_pi_odd(n);
    }
    uint64_t sq = isqrt_u64(n);
    uint64_t y = icbrt_u64(n);
    uint64_t *primes = NULL;
    size_t b_pi = primes_up_to(sq, &primes);
    size_t a_pi = bisect_right(primes, b_pi, y);

    uint8_t pat_doubled[PAT_LEN * 2u];
    uint64_t w6_words[HALF_WORDS];
    uint16_t w6_pre[HALF_WORDS];
    build_m6_tables(pat_doubled, w6_words, w6_pre);

    uint64_t max_x = n / (y + 1u);
    size_t n_bytes = (size_t)(max_x / 30u) + 1u;
    size_t n_words = (n_bytes + 7u) >> 3;
    uint64_t *words = (uint64_t *)malloc(n_words * sizeof(uint64_t));
    size_t ppos = 0;
    for (size_t wi = 0; wi < n_words; wi++) {
        uint64_t word = 0;
        memcpy(&word, pat_doubled + ppos, 8u);
        words[wi] = word;
        ppos += 8u;
        if (ppos >= PAT_LEN) {
            ppos -= PAT_LEN;
        }
    }

    size_t n_blocks = (n_words + BLK_WORDS - 1u) >> BLK_SHIFT;
    uint32_t *bit = (uint32_t *)calloc(n_blocks + 1u, sizeof(uint32_t));
    for (size_t wi = 0; wi < n_words; wi++) {
        uint32_t c = (uint32_t)__builtin_popcountll(words[wi]);
        for (size_t idx = (wi >> BLK_SHIFT) + 1u; idx <= n_blocks; idx += idx & (0u - idx)) {
            bit[idx] += c;
        }
    }

    Ctx ctx;
    ctx.primes = primes;
    ctx.a_pi = a_pi;
    ctx.n = n;
    ctx.y = y;
    ctx.w6_words = w6_words;
    ctx.w6_pre = w6_pre;
    ctx.words = words;
    ctx.bit = bit;
    ctx.n_blocks = n_blocks;
    ctx.n_bytes = n_bytes;

    int64_t s1 = (int64_t)phi6(n, w6_words, w6_pre) + s1_dfs(&ctx, 1u, 1, 7u);

    int64_t s2 = 0;
    size_t first_fast = a_pi + 1u;
    for (size_t i = 7u; i <= a_pi; i++) {
        uint64_t p = primes[i];
        uint64_t p2 = p * p;
        if (p2 > y) {
            uint64_t lim = n / (p2 * p);
            if (lim > p) {
                for (size_t j = i + 1u; j <= a_pi; j++) {
                    uint64_t q = primes[j];
                    if (q > lim) {
                        break;
                    }
                    s2 += (int64_t)bit_prefix_bit(n / (p * q), words, bit);
                }
            } else {
                first_fast = i;
                break;
            }
        } else {
            s2 -= s2_dfs(&ctx, p, p2, 1u, 1, i + 1u);
        }
        clear_prime(p, words, bit, n_blocks, n_bytes);
    }

    for (size_t i = first_fast; i <= a_pi; i++) {
        clear_prime_fast(primes[i], words, n_bytes);
    }
    free(bit);

    uint32_t *word_pre = (uint32_t *)malloc(n_words * sizeof(uint32_t));
    uint32_t wacc = 0;
    for (size_t wi = 0; wi < n_words; wi++) {
        word_pre[wi] = wacc;
        wacc += (uint32_t)__builtin_popcountll(words[wi]);
    }

    for (size_t i = 7u; i <= a_pi; i++) {
        uint64_t p = primes[i];
        uint64_t p2 = p * p;
        if (p2 <= y) {
            continue;
        }
        uint64_t lim = n / (p2 * p);
        size_t j_start = i + 1u;
        while (j_start <= a_pi && primes[j_start] <= lim) {
            j_start++;
        }
        if (j_start > a_pi) {
            continue;
        }
        for (size_t j = j_start; j <= a_pi; j++) {
            uint64_t q = primes[j];
            uint64_t x = n / (p * q);
            if (x < p) {
                s2 += (int64_t)(a_pi - j + 1u);
                break;
            }
            uint64_t pi_x;
            if (x <= y) {
                pi_x = (uint64_t)bisect_right(primes, b_pi, x);
            } else {
                pi_x = bit_prefix(x, words, word_pre) + (uint64_t)a_pi - 1u;
            }
            s2 += (int64_t)pi_x - (int64_t)i + 2;
        }
    }

    int64_t p2_sum = 0;
    for (size_t i = a_pi + 1u; i <= b_pi; i++) {
        uint64_t q = n / primes[i];
        uint64_t pi_q = bit_prefix(q, words, word_pre) + (uint64_t)a_pi - 1u;
        p2_sum += (int64_t)pi_q - (int64_t)(i - 1u);
    }

    free(word_pre);
    free(words);
    free(primes);
    return (uint64_t)(s1 + s2 + (int64_t)a_pi - 1 - p2_sum);
}

int main(int argc, char **argv) {
    uint64_t n = 10000000ULL;
    if (argc > 1) {
        n = strtoull(argv[1], NULL, 10);
    }
    printf("n=%llu pi=%llu\n", (unsigned long long)n, (unsigned long long)count_primes(n));
    return 0;
}
