//@ returns value
unsigned snapshot(int value) {
    const unsigned& copy = value;
    value = 42;
    return copy;
}

//@ returns 42u
unsigned direct(unsigned value) {
    const unsigned& alias = value;
    value = 42;
    return alias;
}

//@ returns value + 1u
unsigned additive(unsigned value) {
    const unsigned& tmp = value + 1u;
    const unsigned* p = &tmp;
    value = 42;
    return *p;
}

//@ returns value
unsigned widened(signed char value) {
    const unsigned& copy = value;
    const unsigned& other = copy;
    value = 42;
    return other;
}

// A conversion makes a new object. Without one the reference is an alias,
// whatever the expression that names the object looks like.
struct Pair {
    unsigned a, b;
};
unsigned twice(const unsigned& x) { return x + x; }

//@ returns v != 0u ? 1u : 0u
unsigned to_bool(unsigned v) { const bool& r = v; v = 0u; return r; }
//@ returns v & 255u
unsigned narrowed(unsigned v) { const unsigned char& r = v; v = 42u; return r; }
//@ returns v
unsigned long lengthened(unsigned v) { const unsigned long& r = v; v = 42u; return r; }
//@ returns v
unsigned promoted(unsigned v) { const unsigned& r = +v; v = 42u; return r; }
//@ returns 42u
unsigned parenthesized(unsigned v) { const unsigned& r = (v); v = 42u; return r; }
//@ returns 42u
unsigned chain(unsigned v) { const unsigned& r = v; const unsigned& s = r; v = 42u; return s; }
//@ returns v
unsigned element(unsigned v) { unsigned a[2] = {v, 1u}; const int& r = a[0]; a[0] = 42u; return static_cast<unsigned>(r); }
//@ returns v
unsigned member(unsigned v) { Pair p{v, 1u}; const int& r = p.a; p.a = 42u; return static_cast<unsigned>(r); }
//@ returns 42u
unsigned pointee(unsigned v) { unsigned* p = &v; const unsigned& r = *p; v = 42u; return r; }
//@ returns v + v
unsigned call_result(unsigned v) { const unsigned& r = twice(v); v = 42u; return r; }
//@ returns static_cast<unsigned>(v) + static_cast<unsigned>(v)
unsigned call_argument(int v) { unsigned y = twice(v); v = 42; return y; }
//@ returns v + 1u
unsigned writes_through(unsigned v) { unsigned& r = v; const unsigned& s = v; ++r; return s; }
//@ returns v
unsigned deduced_copy(unsigned v) { const auto& r = v + 0u; v = 42u; return r; }
//@ returns 42u
unsigned deduced_alias(unsigned v) { const auto& r = v; v = 42u; return r; }
//@ returns v
unsigned heap_copy(unsigned v) {
    unsigned* p = new unsigned(v);
    const int& r = *p;
    *p = 42u;
    delete p;
    return static_cast<unsigned>(r);
}
//@ returns 42u
unsigned heap_alias(unsigned v) {
    unsigned* p = new unsigned(v);
    const unsigned& r = *p;
    *p = 42u;
    unsigned y = r;
    delete p;
    return y;
}

int main() {
    for (unsigned i = 0; i < 65536; ++i) {
        unsigned x = i * 65537u;
        signed char c = static_cast<signed char>(x);
        if (snapshot(static_cast<int>(x)) != x || direct(x) != 42u) return 1;
        if (additive(x) != x+1u || widened(c) != static_cast<unsigned>(c)) return 2;
    }
    return 0;
}
