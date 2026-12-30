#include <utility>

//@ returns x == 0u ? 5u : x <= 2u ? 7u : x
unsigned choose(unsigned x) {
    switch (x) {
    case 0: return 5;
    case 1:
    case 2: return 7;
    default: return x;
    }
}

// Without a break control runs on, also past a default in the middle.
//@ returns x == 1u ? 3u : x == 2u ? 2u : 0u
unsigned runs_on(unsigned x) {
    unsigned y = 0;
    switch (x) {
    case 1: ++y; [[fallthrough]];
    case 2: y += 2;
    }
    return y;
}
//@ returns x == 1u ? 11u : x == 2u ? 15u : 12u
unsigned default_first(unsigned x) {
    unsigned y = 10;
    switch (x) {
    default: ++y;
    case 1: ++y; break;
    case 2: y += 5;
    }
    return y;
}

// A break ends only the switch, a continue the turn of the loop.
//@ returns ((x & 3u) == 0u ? 0u : (x & 3u) == 1u ? 1u : 11u) + ((x >> 2 & 3u) == 0u ? 0u : (x >> 2 & 3u) == 1u ? 1u : 11u)
unsigned in_a_loop(unsigned x) {
    unsigned n = 0;
    for (unsigned i = 0; i < 2; ++i) {
        switch (x >> 2 * i & 3) {
        case 0: continue;
        case 1: break;
        default: n += 10;
        }
        ++n;
    }
    return n;
}

// Promotion makes the value and the labels comparable.
//@ returns c == 97 ? 1 : c == -1 ? 2 : 0
int by_character(char c) {
    switch (c) {
    case 'a': return 1;
    case static_cast<char>(255): return 2;
    }
    return 0;
}
//@ returns x == 4294967296ul ? 1 : 0
int by_long(unsigned long x) {
    switch (x) {
    case 1ul << 32: return 1;
    default: return 0;
    }
}

// A name of the switch hides an outer one until the switch ends.
//@ returns x == 3u ? 4u : x == 4u ? 104u : x
unsigned scopes(unsigned x) {
    unsigned y = 100;
    switch (x) {
    case 3: {
        unsigned y = x;
        x = y + 1;
        break;
    }
    case 4: x += y;
    }
    return x;
}

// Nobody returns a result for x > 1.
//@ requires x <= 1u
//@ returns 1u - x
unsigned no_default(unsigned x) {
    switch (x) {
    case 0: return 1;
    case 1: return 0;
    }
}
//@ requires x < 3u
//@ returns x + 1u
unsigned marked(unsigned x) {
    switch (x) {
    case 0: return 1;
    case 1: return 2;
    case 2: return 3;
    case 3: __builtin_unreachable();
    default: std::unreachable();
    }
}

int main() {
    for (unsigned x = 0; x < 300; ++x) {
        if (choose(x) != (x == 0 ? 5 : x <= 2 ? 7 : x)) return 1;
        if (runs_on(x) != (x == 1 ? 3 : x == 2 ? 2 : 0)) return 2;
        if (default_first(x) != (x == 1 ? 11 : x == 2 ? 15 : 12)) return 3;
        if (scopes(x) != (x == 3 ? 4 : x == 4 ? 104 : x)) return 4;
    }
    if (in_a_loop(6) != 12 || by_character('\xff') != 2 || by_long(1ul << 32) != 1) return 5;
    return no_default(1) == 0 && marked(2) == 3 ? 0 : 6;
}
