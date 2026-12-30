// A pointer to const denotes one live object that stays the same. Two such
// pointers can denote the same object.
struct Span {
    unsigned first, last;
    const unsigned *data;
    unsigned size() const { return last - first; }
};
struct Pair { unsigned a, b; };
static unsigned sum(const Pair *p) { return p->a + p->b; }

static unsigned width(const Span *s) { return s->last - s->first; }
static unsigned by_reference(const Span &s) { return s.first; }

//@ returns s->last - s->first
unsigned direct(const Span *s) { return s->last - s->first; }
//@ returns s->last - s->first
unsigned method(const Span *s) { return s->size(); }
//@ returns s->last - s->first + s->first
unsigned passed(const Span *s) { return width(s) + by_reference(*s); }
//@ returns p->first ^ q->first
unsigned both(const Span *p, const Span *q) { return p->first ^ q->first; }
// With one object for both, the answer is zero.
//@ requires p->a == q->a && p->b == q->b
//@ returns 0u
unsigned equal(const Pair *p, const Pair *q) { return sum(p) - sum(q); }
//@ requires s->first <= s->last
//@ ensures result <= s->last
unsigned bounded(const Span *s) {
    unsigned n = 0u;
    if (s->first < s->last) n = s->last - s->first;
    return n;
}
//@ returns x + 5u
unsigned local(unsigned x) {
    Pair p = {x, 5u};
    return sum(&p);
}

static unsigned at(const unsigned *p) { return *p; }
//@ requires *p <= 100u && *q <= 100u
//@ ensures result == *p * *q + 1u
unsigned product(const unsigned *p, const unsigned *q) { return at(p) * *q + 1u; }
//@ returns x
unsigned address(unsigned x) { return at(&x); }
//@ returns *p
signed char byte(const signed char *p) { return *p; }
// The callee sees the variable as it is at each call.
//@ returns x + x + 1u
unsigned later(unsigned x) {
    unsigned old = at(&x);
    x = x + 1u;
    return old + at(&x);
}
//@ returns 7u - x
unsigned scopes(unsigned x) {
    unsigned y = 0u;
    {
        unsigned x = 7u;
        y = at(&x);
    }
    return y - at(&x);
}
//@ returns x + 9u
unsigned changed(unsigned x) {
    Pair p = {x, 5u};
    unsigned old = sum(&p);
    p.b = 9u;
    return old * 0u + sum(&p);
}
