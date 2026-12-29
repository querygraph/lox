// The bridge test copies the live headers and adds only contract comments.
#include "probe.h"

// The default Vec owns no storage. Check that assumption at destruction.
void xfree(void* p) { if (p) std::abort(); }

int main() {
    Vec<unsigned> v;
    v.n = 31;
    v.clear();
    if (!v.empty() || v.n != 0) return 1;
    ProbeBudget b;
    const u64 edge = 1ull << 24;
    const u64 limits[] = {0, 1, 127, 8191, 8192, 8193, edge-1, edge, edge+1, ~0ull};
    for (unsigned i = 0; i < 65536u; ++i) {
        const u64 spent = u64(i) - 64;
        const u64 limit = limits[i % 10];
        b.begin(spent);
        if (b.inside || b.lost || b.limit != b.START || b.steps0 != spent) return 2;
        b.limit = limit;
        b.inside = i;
        b.ended(spent);
        if (b.inside != i+spent || b.limit != (limit>b.START ? limit>>1 : limit)) return 3;
        b.limit = limit;
        b.lost = 100;
        b.ran_out(spent);
        if (b.inside != i+2*spent || b.lost != 100+spent) return 4;
        if (b.limit != (limit>=edge ? limit : limit+limit)) return 5;
        const u64 steps = 3*spent + i;
        const u64 earned = 8192 + ((steps - b.steps0 - b.inside) * b.EARN16 >> 4);
        if (b.next(steps) != (earned < b.lost + b.limit ? b.SHORT : b.limit)) return 6;
    }
    return 0;
}
