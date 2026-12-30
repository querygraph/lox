// Header names have the exact type that FTLC gives them. Types of the same
// size still select different functions and specializations.
#include <cstdint>
#include <cstddef>

static unsigned pick(unsigned long) { return 1u; }
static unsigned pick(unsigned long long) { return 2u; }
static unsigned pick(long) { return 3u; }
static unsigned pick(long long) { return 4u; }
static unsigned pick(int) { return 5u; }
static unsigned pick(unsigned) { return 6u; }

template <class T> struct Rank { static constexpr unsigned value = 0; };
template <> struct Rank<unsigned long> { static constexpr unsigned value = 1; };
template <> struct Rank<unsigned long long> { static constexpr unsigned value = 2; };

template <class T> static unsigned nested(T x) { return pick(x); }

//@ returns 1u
unsigned word(uint64_t x) { return pick(x); }
//@ returns 3u
unsigned signed_word(int64_t x) { return pick(x); }
//@ returns 1u
unsigned size(size_t x) { return pick(x); }
//@ returns 3u
unsigned difference(ptrdiff_t x) { return pick(x); }
//@ returns 6u
unsigned narrow(uint32_t x) { return pick(x); }
//@ returns 5u
unsigned promoted(uint16_t x) { return pick(x); }
//@ returns 1u
unsigned macro(unsigned x) { return pick(UINT64_MAX); }
//@ returns 3u
unsigned signed_macro(unsigned x) { return pick(INT64_MAX); }
//@ returns 1u
unsigned specialized(unsigned x) { return Rank<uint64_t>::value; }
//@ returns 1u
unsigned deduced(uint64_t x) { return nested(x); }
//@ returns 2u
unsigned long_long(unsigned long long x) { return nested(x); }

template <class T> static unsigned kind(T x) {
    if constexpr (sizeof(T) == 8) return 8u;
    else if constexpr (sizeof(T) == 1) return 1u;
    else return sizeof x + 100u;
}
//@ returns 9u
unsigned by_size(uint64_t x) { return kind(x) + kind(static_cast<uint8_t>(x)); }
//@ returns x + 104u
unsigned other_size(unsigned x) { return x + kind(x); }
//@ returns 14u
unsigned array_size(unsigned x) { const unsigned short a[3] = {1, 2, 3}; return sizeof(a) + sizeof(int64_t); }
