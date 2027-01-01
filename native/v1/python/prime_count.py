import math
import sys

SEG_BYTES = 32768
SEG_WORDS = 4096
SEG_SPAN = SEG_BYTES * 30
PAT_LEN = 1001
WHEEL_RES = (1, 7, 11, 13, 17, 19, 23, 29)
W30_BIT = (
    8, 0, 8, 8, 8, 8, 8, 1, 8, 8, 8, 2, 8, 3, 8, 8,
    8, 4, 8, 5, 8, 8, 8, 6, 8, 8, 8, 8, 8, 7, 8, 8,
)
W30_LE = (
    0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7, 15, 15, 15,
    15, 31, 31, 63, 63, 63, 63, 127, 127, 127, 127, 127, 127, 255, 255, 255,
)
SMALL_PI = (0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6)
MASK64 = (1 << 64) - 1


def small_primes_from_17(limit: int) -> list[int]:
    if limit < 17:
        return []
    odd_lim = (limit - 1) >> 1
    sieve = bytearray(b"\x01") * (odd_lim + 1)
    r = math.isqrt(limit)
    r_lim = (r - 1) >> 1
    for i in range(1, r_lim + 1):
        if sieve[i]:
            p = (i << 1) + 1
            start = (p * p - 1) >> 1
            count = ((odd_lim - start) // p) + 1
            sieve[start : odd_lim + 1 : p] = b"\x00" * count
    return [(i << 1) + 1 for i in range(8, odd_lim + 1) if sieve[i]]


def build_presieve_pattern() -> bytearray:
    pat = bytearray([0xFF]) * PAT_LEN
    for p in (7, 11, 13):
        step = p << 1
        k = p
        while k < 30030:
            bit = W30_BIT[k % 30]
            if bit < 8:
                pat[k // 30] &= 0xFF ^ (1 << bit)
            k += step
    return pat


def count_primes(n: int) -> int:
    if n <= 16:
        return SMALL_PI[n]
    sq = math.isqrt(n)
    primes = small_primes_from_17(sq)
    num_primes = len(primes)
    pat = build_presieve_pattern()
    pat_doubled = pat + pat

    seg = bytearray(SEG_BYTES)
    active_p: list[int] = []
    active_off: list[list[int]] = []
    active_mask: list[list[int]] = []
    next_idx = 0
    pat_pos = 0
    total = 6
    seg_low_byte = 0
    max_byte = n // 30

    while seg_low_byte <= max_byte:
        seg_low_int = seg_low_byte * 30
        seg_end_int = seg_low_int + SEG_SPAN

        pos = 0
        while pos < SEG_BYTES:
            chunk = SEG_BYTES - pos
            if chunk > PAT_LEN:
                chunk = PAT_LEN
            seg[pos : pos + chunk] = pat_doubled[pat_pos : pat_pos + chunk]
            pos += chunk
            pat_pos += chunk
            if pat_pos >= PAT_LEN:
                pat_pos -= PAT_LEN

        if seg_low_byte == 0:
            seg[0] &= 0xFE

        while next_idx < num_primes:
            p = primes[next_idx]
            if p * p >= seg_end_int:
                break
            base = (p // 30) * 30
            offs = [0] * 8
            masks = [0] * 8
            for j in range(8):
                k = base + WHEEL_RES[j]
                if k < p:
                    k += 30
                first = k * p
                offs[j] = (first // 30) - seg_low_byte
                masks[j] = 0xFF ^ (1 << W30_BIT[first % 30])
            active_p.append(p)
            active_off.append(offs)
            active_mask.append(masks)
            next_idx += 1

        seg_bytes_used = SEG_BYTES
        if seg_low_byte + SEG_BYTES > max_byte:
            seg_bytes_used = (max_byte - seg_low_byte) + 1

        for ai in range(len(active_p)):
            p = active_p[ai]
            offs = active_off[ai]
            masks = active_mask[ai]
            for j in range(8):
                idx = offs[j]
                m = masks[j]
                while idx < seg_bytes_used:
                    seg[idx] &= m
                    idx += p
                offs[j] = idx - seg_bytes_used

        if seg_low_byte + SEG_BYTES > max_byte:
            last_byte = max_byte - seg_low_byte
            seg[last_byte] &= W30_LE[n % 30]
            for bi in range(last_byte + 1, seg_bytes_used):
                seg[bi] = 0
            val = int.from_bytes(seg[:seg_bytes_used], "little")
            total += val.bit_count()
        else:
            val = int.from_bytes(seg, "little")
            total += val.bit_count()

        seg_low_byte += SEG_BYTES

    return total


def main() -> None:
    n = 10000000
    if len(sys.argv) > 1:
        n = int(sys.argv[1])
    print(f"n={n} pi={count_primes(n)}")


if __name__ == "__main__":
    main()
