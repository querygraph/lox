struct Counter {
    unsigned n, seen;

    unsigned read() const { return n; }

    //@ ensures this->n == n
    void assign(unsigned n) { this->n = n; }

    //@ ensures this->n == 0u
    void clear() { n = 0u; }

    //@ ensures this->n == (reset ? 0u : old(this->n) + 1u)
    //@ ensures this->seen == (reset ? old(this->seen) : old(this->n))
    //@ ensures result == this->n
    unsigned advance(bool reset) {
        if (reset) {
            n = 0u;
            return n;
        }
        seen = n;
        ++n;
        return read();
    }

    //@ requires this->n < 100u
    //@ ensures this->seen == old(this->n)
    //@ ensures this->n == old(this->n) + 1u
    void tick() {
        this->seen = n;
        this->n += 1u;
    }
};

int main() {
    for (unsigned i=0; i<512; ++i) {
        unsigned n=i-4u;
        Counter c{0u, 21u};
        c.assign(n);
        if (c.n != n || c.seen != 21u) return 1;
        if (c.advance(false) != n+1u || c.n != n+1u || c.seen != n) return 2;
        if (c.advance(true) != 0u || c.n || c.seen != n) return 3;
        c.tick();
        if (c.n != 1u || c.seen != 0u) return 4;
        c.clear();
        if (c.n || c.seen != 0u) return 5;
    }
    return 0;
}
