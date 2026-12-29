#include <array>
#include <initializer_list>
#include <span>
#include <vector>

//@ returns x + 10u
unsigned revisit(unsigned x) {
    unsigned a[3] = {x,2u,3u};
    unsigned s = 0;
    for (auto value : a) {
        s += value;
        a[1] = 7u;
    }
    return s;
}

//@ returns (a[0] ^ a[1]) ^ a[2]
unsigned reduce(const std::array<unsigned,3>& a) {
    unsigned v = 0;
    for (unsigned x : a) v ^= x;
    return v;
}

//@ returns a != 0u ? a : b
unsigned first(unsigned a, unsigned b) {
    std::vector<unsigned> xs;
    xs.push_back(a);
    xs.push_back(b);
    unsigned answer = 0;
    for (auto v : xs) {
        if (!v) continue;
        answer = v;
        break;
    }
    return answer;
}

//@ requires xs.size() <= 8u
//@ returns xs.size()
unsigned count(std::span<const unsigned> xs) {
    unsigned n = 0;
    for (auto value : xs) ++n;
    return n;
}

//@ returns b
unsigned literals(unsigned a, unsigned b) {
    unsigned y = 0;
    for (unsigned x : {a, b, a}) y ^= x;
    return y;
}

//@ returns a + b
unsigned named(unsigned a, unsigned b) {
    std::initializer_list<unsigned> xs = {a,b};
    unsigned y = 0;
    for (unsigned x : xs) y += x;
    return y;
}

int main() {
    unsigned backing[8] = {};
    for (unsigned i=0; i<=8; ++i) {
        if (count(std::span<const unsigned>(backing,i)) != i) return 1;
    }
    for (unsigned i=0; i<65536; ++i) {
        unsigned a = i - 9u, b = i * i;
        if (revisit(a) != a+10u || reduce({a,b,a}) != b) return 2;
        if (first(a,b) != (a ? a : b) || first(0,b) != b) return 3;
        if (literals(a,b) != b || named(a,b) != a+b) return 4;
    }
    return 0;
}
