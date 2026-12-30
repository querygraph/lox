// The contracts say what each count means. They use no compiler function.
//@ requires x != 0u
//@ ensures result >= 0 && result < 32 && (x >> result & 1u) == 1u
//@ ensures (x & (1u << result) - 1u) == 0u
int lowest(unsigned x) { return __builtin_ctz(x); }
//@ requires x != 0u
//@ ensures result >= 0 && result < 32 && x >> 31 - result == 1u
int leading(unsigned x) { return __builtin_clz(x); }
//@ requires x != 0ul
//@ ensures result >= 0 && result < 64 && (x >> result & 1ul) == 1ul
int lowest_long(unsigned long x) { return __builtin_ctzl(x); }
//@ requires x != 0ul
//@ ensures result >= 0 && result < 64 && x >> 63 - result == 1ul
int leading_long(unsigned long long x) { return __builtin_clzll(x); }

//@ returns static_cast<int>((x & 1u) + (x >> 1 & 1u) + (x >> 2 & 1u) + (x >> 3 & 1u))
int ones(unsigned x) { return __builtin_popcount(x & 15); }
//@ returns x == 0u ? 0 : 1
int single(unsigned x) { return __builtin_popcountll(x & -x); }

//@ returns x >> 24 | (x >> 8 & 0xff00u) | (x << 8 & 0xff0000u) | x << 24
unsigned reversed(unsigned x) { return __builtin_bswap32(x); }
//@ returns x
unsigned long restored(unsigned long x) { return __builtin_bswap64(__builtin_bswap64(x)); }

//@ returns x < 10u ? x : 10u
unsigned clamp(unsigned x) {
    if (__builtin_expect(x < 10, 1)) return x;
    return 10;
}

// Lox has no model of a volatile variable. The contract leaves out the
// inputs that would need one.
unsigned observed(unsigned x) { volatile unsigned y = x; return y; }
//@ requires x < 8u
//@ returns 2u * x
unsigned in_part(unsigned x) {
    if (x >= 8) return observed(x);
    return x * 2;
}
//@ requires x != 3u
//@ returns x == 0u ? 1u : 0u
unsigned short_circuit(unsigned x) { return x == 0 || (x == 3 && observed(x) == 3); }

int main() {
    if (lowest(40) != 3 || leading(40) != 26 || lowest_long(1ul << 40) != 40) return 1;
    if (leading_long(1ull << 40) != 23 || ones(0xfb) != 3 || single(12) != 1) return 2;
    if (reversed(0x01020304) != 0x04030201 || restored(77) != 77) return 3;
    return clamp(5) == 5 && in_part(7) == 14 && in_part(9) == 9 && short_circuit(3) ? 0 : 4;
}
