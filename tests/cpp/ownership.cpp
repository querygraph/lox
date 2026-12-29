#include <memory>
#include <utility>

//@ returns x + 2u
unsigned alias(unsigned x) {
    unsigned *p = new unsigned(x);
    unsigned *q = p;
    unsigned &r = *q;
    r += 2u;
    unsigned v = *p;
    delete p;
    return v;
}

//@ returns x + 2u
unsigned two(unsigned x) {
    unsigned *p = new unsigned[2]{x, 1u};
    p[1] += 1u;
    unsigned result = p[0] + p[1];
    delete[] p;
    return result;
}

//@ returns x
unsigned transfer(unsigned x) {
    auto old = std::make_unique<unsigned>(x);
    unsigned *observation = old.get();
    std::unique_ptr<unsigned> current = std::move(old);
    if (!current) return 99u;
    if (x == 0u) return *current;
    return *observation;
}

//@ returns x
unsigned give_back(unsigned x) {
    auto p = std::make_unique<unsigned>(x);
    unsigned *q = p.release();
    unsigned result = *q;
    delete q;
    return result;
}

int main() {
    for (unsigned i=0; i<4096; ++i) {
        unsigned x=i-2;
        if (alias(x)!=x+2 || two(x)!=x+2 || transfer(x)!=x || give_back(x)!=x) return 1;
    }
    return 0;
}
