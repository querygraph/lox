// Linked to the generated FTLC unit without any proof runtime.
#include "generated.h"

static uint64_t expected_mix(uint64_t x) {
  for (unsigned k = 0; k < 2; k++) x = (x ^ (x >> 32)) * 0xd6e8feb86659fd93ull;
  return x ^ (x >> 32);
}
static uint64_t expected_pair(uint64_t x, uint64_t y) {
  return expected_mix(x*0x9e3779b97f4a7c15ull + y + 0x7f4a7c159e3779b9ull);
}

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
    if (two(y, x) != xy || under(xy, x) != ((uint64_t(y) << 32) | x)) return 5;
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
    if (name_len(x) != x % (1u<<30) || name_kind(x) != x / (1u<<30)) return 18;
    if (row_number(x) != x / 3) return 19;
    if (list_arity(x,y,x,x)!=2 || list_arity(x,x,x+1,y)!=4 || list_arity(x,x+1,x+2,x+3)!=3) return 20;
    if (newest(x,y) != (int32_t(x) >= int32_t(y) ? x : y)) return 21;
    uint32_t value = x % 100000000u, digits = value;
    uint64_t packed = 0;
    for (unsigned k=0; k<8; ++k) { packed = (packed<<8) | (digits%10); digits/=10; }
    if (eight_digits(packed) != value) return 22;
    if (most_lets(xy) != xy/40+16 || most_crefs(xy) != xy/20+16) return 23;
    uint32_t r=x/3;
    uint32_t group=((r/16)*0x9e3779b1u)/128;
    if (wide_place(x,y) != ((group*16 + r%16) & y)) return 24;
    uint64_t m = (xy ^ ordered) * 0x9e3779b97f4a7c15ull;
    if (hstep(xy,ordered)!=(m^(m>>32)) || hfin(xy)!=(xy*0xd6e8feb86659fd93ull>>32)) return 25;
    if (mix64(xy)!=expected_mix(xy) || hash2(xy,ordered)!=expected_pair(xy,ordered)) return 26;
    if (hash3(xy,ordered,i)!=expected_pair(expected_pair(xy,ordered),i)) return 27;
    if (is_open(x) != ((x >> 26) & 1)) return 28;
    uint64_t rate = (i & 255) + 1u;
    uint64_t earned = 8192 + rate * (xy - x - i) / 16;
    uint64_t allowance = earned < y + ordered ? 128 : ordered;
    if (probe_next(xy, rate, 128, i, ordered, y, x) != allowance) return 29;
    int32_t delta = int32_t(y - x);
    if (in_reach(x, y) != (delta > -33554432 && delta < 33554432)) return 30;
    uint32_t mark = i & 63u;
    uint32_t link = make_link(x,y,mark);
    if (link != (uint32_t(y - x + 33554432u) * 64 + mark)) return 31;
    if (linked_row(x,link) != x + link/64 - 33554432u) return 32;
    if (!same_mark(mark,link) || same_mark(x,y) != (x%64 == y%64)) return 33;
    uint32_t tag = x & 15u;
    uint64_t first = (uint64_t(x & 143u)<<32) + y;
    for (unsigned names=0; names<=1; ++names) {
      uint32_t c = names || (tag != 4 && tag != 5) ? x : 0;
      uint64_t second = (uint64_t(i)<<32) + c;
      uint64_t key = tag == 3
        ? (0x9e3779b97f4a7c15ull*y + 0xd1b54a32d192ed03ull*i) >> 32
        : expected_pair(expected_pair(first,second), x+y);
      if (node_hash(x,y,i,x,x+y,names) != key) return 34;
    }
    x = y;
  }
}
