#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SEG_BYTES 32768u
#define SEG_WORDS 4096u
#define SEG_SPAN (SEG_BYTES * 30u)
#define PAT_LEN 1001u

static const uint64_t WHEEL_RES[8] = { 1, 7, 11, 13, 17, 19, 23, 29 };
static const uint8_t W30_BIT[32] = {
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8
};
static const uint8_t W30_LE[32] = {
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255
};
static const uint64_t SMALL_PI[17] = {
    0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6
};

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

static size_t small_primes_from_17(uint64_t limit, uint64_t **out) {
    if (limit < 17) {
        *out = NULL;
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
    size_t count = 0;
    for (size_t i = 8; i <= odd_lim; i++) {
        count += sieve[i];
    }
    uint64_t *primes = (uint64_t *)malloc(count * sizeof(uint64_t));
    size_t k = 0;
    for (size_t i = 8; i <= odd_lim; i++) {
        if (sieve[i]) {
            primes[k++] = (uint64_t)((i << 1) + 1u);
        }
    }
    free(sieve);
    *out = primes;
    return count;
}

static void build_presieve_pattern(uint8_t pat_doubled[PAT_LEN * 2u]) {
    uint8_t pat[PAT_LEN];
    memset(pat, 0xFF, PAT_LEN);
    static const uint64_t small[3] = { 7, 11, 13 };
    for (size_t s = 0; s < 3; s++) {
        uint64_t p = small[s];
        uint64_t step = p << 1;
        for (uint64_t k = p; k < 30030u; k += step) {
            uint8_t bit = W30_BIT[k % 30u];
            if (bit < 8u) {
                pat[k / 30u] &= (uint8_t)(0xFFu ^ (1u << bit));
            }
        }
    }
    memcpy(pat_doubled, pat, PAT_LEN);
    memcpy(pat_doubled + PAT_LEN, pat, PAT_LEN);
}

static uint64_t count_primes(uint64_t n) {
    if (n <= 16u) {
        return SMALL_PI[n];
    }
    uint64_t sq = isqrt_u64(n);
    uint64_t *primes = NULL;
    size_t num_primes = small_primes_from_17(sq, &primes);
    uint8_t pat_doubled[PAT_LEN * 2u];
    build_presieve_pattern(pat_doubled);

    uint8_t *seg = (uint8_t *)malloc(SEG_BYTES);
    uint64_t *active_p = (uint64_t *)malloc((num_primes > 0 ? num_primes : 1u) * sizeof(uint64_t));
    uint64_t *active_off = (uint64_t *)malloc((num_primes > 0 ? num_primes : 1u) * 8u * sizeof(uint64_t));
    uint8_t *active_mask = (uint8_t *)malloc((num_primes > 0 ? num_primes : 1u) * 8u);

    size_t active_len = 0;
    size_t next_idx = 0;
    size_t pat_pos = 0;
    uint64_t total = 6u;
    uint64_t seg_low_byte = 0;
    uint64_t max_byte = n / 30u;

    while (seg_low_byte <= max_byte) {
        uint64_t seg_low_int = seg_low_byte * 30u;
        uint64_t seg_end_int = seg_low_int + SEG_SPAN;

        size_t pos = 0;
        while (pos < SEG_BYTES) {
            size_t chunk = SEG_BYTES - pos;
            if (chunk > PAT_LEN) {
                chunk = PAT_LEN;
            }
            memcpy(seg + pos, pat_doubled + pat_pos, chunk);
            pos += chunk;
            pat_pos += chunk;
            if (pat_pos >= PAT_LEN) {
                pat_pos -= PAT_LEN;
            }
        }

        if (seg_low_byte == 0) {
            seg[0] &= 0xFEu;
        }

        while (next_idx < num_primes) {
            uint64_t p = primes[next_idx];
            if (p * p >= seg_end_int) {
                break;
            }
            uint64_t base = (p / 30u) * 30u;
            size_t slot = active_len * 8u;
            for (size_t j = 0; j < 8u; j++) {
                uint64_t k = base + WHEEL_RES[j];
                if (k < p) {
                    k += 30u;
                }
                uint64_t first = k * p;
                active_off[slot + j] = (first / 30u) - seg_low_byte;
                active_mask[slot + j] = (uint8_t)(0xFFu ^ (1u << W30_BIT[first % 30u]));
            }
            active_p[active_len] = p;
            active_len++;
            next_idx++;
        }

        uint64_t seg_bytes_used = SEG_BYTES;
        int is_last = 0;
        if (seg_low_byte + SEG_BYTES > max_byte) {
            seg_bytes_used = (max_byte - seg_low_byte) + 1u;
            is_last = 1;
        }

        for (size_t ai = 0; ai < active_len; ai++) {
            uint64_t p = active_p[ai];
            size_t slot = ai * 8u;
            for (size_t j = 0; j < 8u; j++) {
                uint64_t idx = active_off[slot + j];
                uint8_t m = active_mask[slot + j];
                while (idx < seg_bytes_used) {
                    seg[idx] &= m;
                    idx += p;
                }
                active_off[slot + j] = idx - seg_bytes_used;
            }
        }

        if (is_last) {
            size_t last_byte = (size_t)(max_byte - seg_low_byte);
            seg[last_byte] &= W30_LE[n % 30u];
            if (last_byte + 1u < seg_bytes_used) {
                memset(seg + last_byte + 1u, 0, (size_t)seg_bytes_used - (last_byte + 1u));
            }
            size_t full_words = (size_t)(seg_bytes_used >> 3);
            for (size_t w = 0; w < full_words; w++) {
                uint64_t word = 0;
                memcpy(&word, seg + (w << 3), 8u);
                total += (uint64_t)__builtin_popcountll(word);
            }
            size_t rem_bytes = (size_t)(seg_bytes_used & 7u);
            if (rem_bytes > 0) {
                uint64_t word = 0;
                memcpy(&word, seg + (full_words << 3), rem_bytes);
                total += (uint64_t)__builtin_popcountll(word);
            }
        } else {
            for (size_t w = 0; w < SEG_WORDS; w++) {
                uint64_t word = 0;
                memcpy(&word, seg + (w << 3), 8u);
                total += (uint64_t)__builtin_popcountll(word);
            }
        }

        seg_low_byte += SEG_BYTES;
    }

    free(active_mask);
    free(active_off);
    free(active_p);
    free(seg);
    free(primes);
    return total;
}

int main(int argc, char **argv) {
    uint64_t n = 10000000ULL;
    if (argc > 1) {
        n = strtoull(argv[1], NULL, 10);
    }
    printf("n=%llu pi=%llu\n", (unsigned long long)n, (unsigned long long)count_primes(n));
    return 0;
}
