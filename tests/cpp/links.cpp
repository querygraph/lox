// The bridge test supplies PluPlu's reader before these functions.
//@ requires mark < 64u
//@ returns id
u32 round_id(u32 hang, u32 id, u32 mark) {
    if (!in_reach(hang, id)) return id;
    return linked_row(hang, make_link(hang, id, mark));
}

//@ requires mark < 64u
//@ returns true
bool round_mark(u32 hang, u32 id, u32 mark) {
    return same_mark(make_link(hang, id, mark), mark);
}

//@ returns (int)(id - hang) > -33554432 && (int)(id - hang) < 33554432
bool within_range(u32 hang, u32 id) { return in_reach(hang, id); }

int main() {
    const u32 middle = 33554432u;
    const u32 offsets[] = {0, 1, -1u, middle, middle - 1, middle + 1,
                           0u - middle, 1u - middle, -1u - middle, 1u << 31};
    for (u32 i = 0; i < 65536; ++i) {
        u32 base = i * 1664525u + 1013904223u;
        u32 delta = i % 2 ? offsets[(i / 2) % 10] : base % (2 * middle) - middle;
        u32 row = base + delta, mark = i & 63u;
        int d = int(row - base);
        bool in = d > -33554432 && d < 33554432;
        if (in != within_range(base, row)) return 1;
        if (round_id(base, row, mark) != row) return 2;
        if (!round_mark(base, row, mark)) return 3;
        if ((make_link(base, row, mark) & 63u) != mark) return 4;
    }
    // Widening the mark to seven bits changes the saved row.
    if (round_id(0u, 0u, 64u) != 1u) return 5;
    return 0;
}
