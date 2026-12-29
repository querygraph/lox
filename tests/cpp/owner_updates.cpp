#include <memory>
#include <utility>
//@ returns x
unsigned reset_self(unsigned x) {
    auto p = std::make_unique<unsigned>(x);
    p.reset(p.release());
    return *p;
}
//@ returns x + 1u
unsigned replace(unsigned x) {
    auto old = std::make_unique<unsigned>(x);
    auto next = std::make_unique<unsigned>(x+1u);
    unsigned* previous = old.get();
    unsigned* current = next.get();
    old = std::move(next);
    if (next) return 0u;
    return *current;
}
//@ returns x
unsigned self_move(unsigned x) {
    auto p = std::make_unique<unsigned>(x);
    p = std::move(p);
    return *p;
}
//@ returns x + 1u
unsigned exchange(unsigned x) {
    auto p = std::make_unique<unsigned>(x);
    auto q = std::make_unique<unsigned>(x+1u);
    p.swap(q);
    q = nullptr;
    return *p;
}
int main() {
    for (unsigned i = 0; i < 4096; ++i) {
        unsigned x = i - 2u;
        if (reset_self(x) != x || self_move(x) != x) return 1;
        if (replace(x) != x + 1u || exchange(x) != x + 1u) return 2;
    }
    return 0;
}
