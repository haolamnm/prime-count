import bisect
import math
import sys

WHEEL_RES = (1, 7, 11, 13, 17, 19, 23, 29)
W30_BIT = (
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
)
W30_LE = (
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
)
M6 = 30030
M6_HALF = 15015
PHI6 = 5760
PAT_LEN = 1001
HALF_WORDS = 63
BLK_WORDS = 16
BLK_SHIFT = 4


def icbrt(n: int) -> int:
    r = int(round(n ** (1.0 / 3.0)))
    while (r + 1) * (r + 1) * (r + 1) <= n:
        r += 1
    while r * r * r > n:
        r -= 1
    return r


def small_pi_odd(n: int) -> int:
    if n < 2:
        return 0
    if n == 2:
        return 1
    lim = (n - 1) >> 1
    sieve = bytearray(b"\x01") * (lim + 1)
    r = math.isqrt(n)
    r_lim = (r - 1) >> 1
    for i in range(1, r_lim + 1):
        if sieve[i]:
            p = (i << 1) + 1
            start = (p * p - 1) >> 1
            cnt = ((lim - start) // p) + 1
            sieve[start : lim + 1 : p] = b"\x00" * cnt
    return sum(sieve)


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return [0]
    odd_lim = (limit - 1) >> 1
    sieve = bytearray(b"\x01") * (odd_lim + 1)
    r = math.isqrt(limit)
    r_lim = (r - 1) >> 1
    for i in range(1, r_lim + 1):
        if sieve[i]:
            p = (i << 1) + 1
            start = (p * p - 1) >> 1
            cnt = ((odd_lim - start) // p) + 1
            sieve[start : odd_lim + 1 : p] = b"\x00" * cnt
    res = [0, 2]
    res.extend((i << 1) + 1 for i in range(1, odd_lim + 1) if sieve[i])
    return res


def build_m6_tables() -> tuple[bytearray, list[int], list[int]]:
    pat = bytearray([0xFF]) * PAT_LEN
    for p in (7, 11, 13):
        step = p << 1
        k = p
        while k < M6:
            bit = W30_BIT[k % 30]
            if bit < 8:
                pat[k // 30] &= 0xFF ^ (1 << bit)
            k += step
    w6_words = [0] * HALF_WORDS
    w6_pre = [0] * HALF_WORDS
    acc = 0
    for wi in range(HALF_WORDS):
        base = wi << 3
        word = 0
        for bi in range(8):
            idx = base + bi
            if idx < 501:
                word |= pat[idx] << (bi << 3)
        w6_words[wi] = word
        w6_pre[wi] = acc
        acc += word.bit_count()
    return pat, w6_words, w6_pre


def phi6_half(r: int, w6_words: list[int], w6_pre: list[int]) -> int:
    b = r // 30
    rem = r - b * 30
    w = b >> 3
    sh = (b & 7) << 3
    mask = ((1 << sh) - 1) | (W30_LE[rem] << sh)
    return w6_pre[w] + (w6_words[w] & mask).bit_count()


def phi6(x: int, w6_words: list[int], w6_pre: list[int]) -> int:
    q, r = divmod(x, M6)
    if r <= M6_HALF:
        return q * PHI6 + phi6_half(r, w6_words, w6_pre)
    return q * PHI6 + (PHI6 - phi6_half(M6 - 1 - r, w6_words, w6_pre))


def bit_prefix(x: int, words: list[int], word_pre: list[int]) -> int:
    b = x // 30
    rem = x - b * 30
    w = b >> 3
    sh = (b & 7) << 3
    mask = ((1 << sh) - 1) | (W30_LE[rem] << sh)
    return word_pre[w] + (words[w] & mask).bit_count()


def bit_prefix_bit(x: int, words: list[int], bit: list[int]) -> int:
    b = x // 30
    rem = x - b * 30
    w = b >> 3
    blk = w >> BLK_SHIFT
    acc = 0
    idx = blk
    while idx > 0:
        acc += bit[idx]
        idx -= idx & -idx
    start = blk << BLK_SHIFT
    for wi in range(start, w):
        acc += words[wi].bit_count()
    sh = (b & 7) << 3
    mask = ((1 << sh) - 1) | (W30_LE[rem] << sh)
    return acc + (words[w] & mask).bit_count()


def clear_bit_and_fenwick(b_idx: int, bit_r: int, words: list[int], bit: list[int], n_blocks: int) -> None:
    wi = b_idx >> 3
    bpos = ((b_idx & 7) << 3) + bit_r
    bm = 1 << bpos
    cur = words[wi]
    if cur & bm:
        words[wi] = cur ^ bm
        t = (wi >> BLK_SHIFT) + 1
        while t <= n_blocks:
            bit[t] -= 1
            t += t & -t


def count_primes(n: int) -> int:
    if n < 16384:
        return small_pi_odd(n)

    sq = math.isqrt(n)
    y = icbrt(n)
    primes = primes_up_to(sq)
    b_pi = len(primes) - 1
    a_pi = bisect.bisect_right(primes, y) - 1

    pat, w6_words, w6_pre = build_m6_tables()
    s1 = phi6(n, w6_words, w6_pre)
    stack = [(1, 1, 7)]
    while stack:
        m, mu, start_i = stack.pop()
        for i in range(start_i, a_pi + 1):
            p = primes[i]
            nm = m * p
            if nm > y:
                break
            nmu = -mu
            s1 += nmu * phi6(n // nm, w6_words, w6_pre)
            if nm * p <= y:
                stack.append((nm, nmu, i + 1))

    max_x = n // (y + 1)
    n_bytes = (max_x // 30) + 1
    n_words = (n_bytes + 7) >> 3
    words = [0] * n_words
    pat2 = pat + pat
    ppos = 0
    for wi in range(n_words):
        words[wi] = int.from_bytes(pat2[ppos : ppos + 8], "little")
        ppos += 8
        if ppos >= PAT_LEN:
            ppos -= PAT_LEN

    n_blocks = (n_words + BLK_WORDS - 1) >> BLK_SHIFT
    bit = [0] * (n_blocks + 1)
    for wi in range(n_words):
        c = words[wi].bit_count()
        idx = (wi >> BLK_SHIFT) + 1
        while idx <= n_blocks:
            bit[idx] += c
            idx += idx & -idx

    def clear_prime(p: int) -> None:
        pb = p // 30
        if pb < n_bytes:
            clear_bit_and_fenwick(pb, W30_BIT[p - pb * 30], words, bit, n_blocks)
        base = pb * 30
        for j in range(8):
            k = base + WHEEL_RES[j]
            if k < p:
                k += 30
            first = k * p
            b_idx = first // 30
            bit_r = W30_BIT[first - b_idx * 30]
            while b_idx < n_bytes:
                clear_bit_and_fenwick(b_idx, bit_r, words, bit, n_blocks)
                b_idx += p

    def clear_prime_fast(p: int) -> None:
        pb = p // 30
        if pb < n_bytes:
            wi = pb >> 3
            bpos = ((pb & 7) << 3) + W30_BIT[p - pb * 30]
            words[wi] &= ~(1 << bpos)
        base = pb * 30
        for j in range(8):
            k = base + WHEEL_RES[j]
            if k < p:
                k += 30
            first = k * p
            b_idx = first // 30
            bit_r = W30_BIT[first - b_idx * 30]
            while b_idx < n_bytes:
                wi = b_idx >> 3
                bpos = ((b_idx & 7) << 3) + bit_r
                words[wi] &= ~(1 << bpos)
                b_idx += p

    def sieve_s2_dfs(i: int, p: int, p2: int, m: int, mu: int, next_idx: int) -> int:
        acc = 0
        sub_stack = [(m, mu, next_idx)]
        while sub_stack:
            cm, cmu, ci = sub_stack.pop()
            for j in range(ci, a_pi + 1):
                q = primes[j]
                nm = cm * q
                if nm > y:
                    break
                nmu = -cmu
                if nm * p > y:
                    x = n // (nm * p)
                    if x >= p2:
                        acc += nmu * bit_prefix_bit(x, words, bit)
                if nm * q <= y:
                    sub_stack.append((nm, nmu, j + 1))
        return acc

    s2 = 0
    first_fast = a_pi + 1
    for i in range(7, a_pi + 1):
        p = primes[i]
        p2 = p * p
        if p2 > y:
            lim = n // (p2 * p)
            if lim > p:
                for j in range(i + 1, a_pi + 1):
                    q = primes[j]
                    if q > lim:
                        break
                    s2 += bit_prefix_bit(n // (p * q), words, bit)
        else:
            s2 -= sieve_s2_dfs(i, p, p2, 1, 1, i + 1)
        if p2 > y and n // (p2 * p) <= p:
            first_fast = i
            break
        clear_prime(p)

    for i in range(first_fast, a_pi + 1):
        clear_prime_fast(primes[i])

    word_pre = [0] * n_words
    acc = 0
    for wi in range(n_words):
        word_pre[wi] = acc
        acc += words[wi].bit_count()

    for i in range(7, a_pi + 1):
        p = primes[i]
        p2 = p * p
        if p2 <= y:
            continue
        lim = n // (p2 * p)
        j_start = i + 1
        while j_start <= a_pi and primes[j_start] <= lim:
            j_start += 1
        if j_start > a_pi:
            continue
        for j in range(j_start, a_pi + 1):
            q = primes[j]
            x = n // (p * q)
            if x < p:
                s2 += a_pi - j + 1
                break
            if x <= y:
                pi_x = bisect.bisect_right(primes, x) - 1
            else:
                pi_x = bit_prefix(x, words, word_pre) + a_pi - 1
            s2 += pi_x - i + 2

    p2_sum = 0
    for i in range(a_pi + 1, b_pi + 1):
        q = n // primes[i]
        pi_q = bit_prefix(q, words, word_pre) + a_pi - 1
        p2_sum += pi_q - (i - 1)

    return s1 + s2 + a_pi - 1 - p2_sum


def main() -> None:
    n = 10000000
    if len(sys.argv) > 1:
        n = int(sys.argv[1])
    print(f"n={n} pi={count_primes(n)}")


if __name__ == "__main__":
    main()
