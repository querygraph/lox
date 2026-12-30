// One loop with an invariant and a measure. The contracts cover every input,
// although no bound on the number of rounds is known.

//@ invariant i <= n && seen <= i
//@ decreases n - i
//@ ensures result <= n
unsigned odd(unsigned n) {
    unsigned seen = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        if (i % 2u == 0u) continue;
        ++seen;
    }
    return seen;
}

//@ requires n <= 4u
//@ invariant i <= n
//@ decreases n - i
//@ ensures result == n || result < n && row[result] == x
unsigned find(const unsigned char (&row)[4], unsigned n, unsigned char x) {
    for (unsigned i = 0u; i < n; ++i)
        if (row[i] == x) return i;
    return n;
}

//@ invariant x != 0u && shift + __builtin_ctz(x) == __builtin_ctz(old(x))
//@ decreases x
//@ requires x != 0u
//@ returns __builtin_ctz(x)
unsigned lowest(unsigned x) {
    unsigned shift = 0u;
    while (true) {
        if (x & 1u) break;
        x >>= 1;
        ++shift;
    }
    return shift;
}

//@ requires n >= 0
//@ invariant 0 <= i && i <= n
//@ decreases n - i
//@ returns n
int upto(int n) {
    int i = 0;
    while (i != n) ++i;
    return i;
}

//@ invariant count + __builtin_popcount(x) == __builtin_popcount(old(x)) && count <= 8
//@ decreases x
//@ returns __builtin_popcount(x)
int ones(unsigned char x) {
    int count = 0;
    while (x) {
        x &= x - 1u;
        ++count;
    }
    return count;
}

//@ requires n != 0u
//@ invariant i < n
//@ decreases n - i
//@ returns n
unsigned at_least_once(unsigned n) {
    unsigned i = 0u;
    do {
        if (i > n) continue;
        ++i;
    } while (i < n);
    return i;
}

enum class State : unsigned char { start, middle, end };
//@ invariant i <= n && s == (i < 2u ? i : 2u)
//@ decreases n - i
//@ returns n >= 2u
bool machine(unsigned n) {
    State s = State::start;
    for (unsigned i = 0u; i < n; ++i) {
        switch (s) {
        case State::start: s = State::middle; break;
        case State::middle: s = State::end; continue;
        case State::end: return true;
        }
    }
    return s == State::end;
}

//@ invariant i <= n && sum == 6u * i
//@ decreases n - i
//@ returns n > 1000u ? 0u : 6u * n + 1u
unsigned nested(unsigned n) {
    if (n > 1000u) return 0u;
    unsigned sum = 0u;
    for (unsigned i = 0u; i < n; ++i)
        for (unsigned k = 1u; k <= 3u; ++k) sum += k;
    if (sum > 6000u) return 5u;
    ++sum;
    return sum;
}

int main() {
    const unsigned char row[4] = {7, 8, 9, 8};
    if (odd(9u) != 4u || find(row, 4u, 8) != 1u || find(row, 1u, 8) != 1u) return 1;
    if (lowest(40u) != 3u || upto(7) != 7 || ones(0xf0) != 4) return 2;
    if (at_least_once(5u) != 5u || machine(1u) || !machine(2u)) return 3;
    return nested(10u) == 61u && nested(2000u) == 0u ? 0 : 4;
}
