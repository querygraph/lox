// Include PluPlu's order.cpp before these callers.
//@ returns 0u
unsigned max_zero() { return max_of({}); }

//@ returns a
unsigned max_one(unsigned a) { return max_of({a}); }

//@ returns a >= b ? a : b
unsigned max_two(unsigned a, unsigned b) { return max_of({a, b}); }

//@ returns a > b ? (a > c ? a : c) : (b > c ? b : c)
unsigned max_three(unsigned a, unsigned b, unsigned c) { return max_of({a, b, c}); }

//@ returns a
unsigned max_seven(unsigned a) { return max_of({0u, a, 0u, a, a, 0u, a}); }

int main() {
    if (max_zero() != 0u) return 1;
    for (unsigned i = 0; i < 65536; ++i) {
        unsigned x = i - 4u, y = i * 65537u, z = ~y;
        unsigned m = x < y ? y : x;
        if (max_two(x, y) != m || max_three(x, y, z) != (m < z ? z : m)) return 2;
        if (max_one(x) != x || max_seven(x) != x) return 3;
    }
    return 0;
}
