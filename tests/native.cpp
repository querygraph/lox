// Linked to the generated FTLC unit without any proof runtime.
#include "generated.h"

int main() {
  uint32_t x = 0;
  for (uint32_t i = 0; i < 65536; ++i) {
    uint32_t y = i == 0 ? 0xffffffffu : x * 1664525u + 1013904223u;
    uint64_t xy = (uint64_t(x) << 32) | y;
    uint64_t ordered = x < y ? xy : (uint64_t(y) << 32) | x;
    if (node_tag(x) != x % 16 || node_lbr(x) != x / 256 || node_sup(x) != x / 512) return 1;
    if (if_flag(x, y, i) != ((x & y) ? i : 0) || if_flag(x, 0, y) != 0) return 2;
    if (under(x, y) != xy || pair_key(x, y) != ordered || ref_pair_key(y, x) != ordered) return 3;
    if (pair_key(x, x) != ((uint64_t(x) << 32) | x)) return 4;
    if (two(y, x) != xy) return 5;
    if (row_at(x) != x * 3 || name_mark(xy, y) != ((uint64_t(x) << 32) | (y + 1))) return 6;
    uint32_t t = i & 15u;
    if (fast_literal(t) != (t >= 9 && t <= 11) || ref_literal(t) != (t >= 8 && t <= 10)) return 7;
    if (is_binder_tag(t) != (t / 2 == 2)) return 8;
    if (app_hash(x, y) != ((0x9E3779B97F4A7C15ull * x + 0xD1B54A32D192ED03ull * y) >> 32)) return 9;
    if (kara_scratch(xy) != ((xy + 32) << 3)) return 10;
    if (lines_between(x, y) != (y > x ? (y - 1) / 32 - x / 32 + 1 : 1)) return 11;
    if (tier_used(x, y) != y - x) return 12;
    if (step_budget(xy, ordered) != (xy < ordered ? xy : ordered)) return 13;
    if (vec_size(x) != x || vec_empty(x) != (x == 0)) return 14;
    if (run_of(y, x) != xy) return 15;
    if (list_op(x, y, x, 2, 3, 4) != (x != 0xffffffffu)) return 16;
    if (list_op(0xffffffffu, x, y, 0xffffffffu, 3, 4)) return 17;
    x = y;
  }
}
