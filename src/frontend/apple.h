// Apple's headers declare the 64-bit types as long long, and FTLC declares
// them as long. Apple's guards keep a declaration that is already there.
#define _INT64_T
#define _UINT64_T
typedef long int64_t;
typedef unsigned long uint64_t;
#include <stdint.h>
#undef INT64_MAX
#undef UINT64_MAX
#define INT64_MAX 9223372036854775807L
#define UINT64_MAX 18446744073709551615UL
// The result has the type of FTLC's uint64_t.
#define __builtin_bswap64(x) static_cast<unsigned long>(__builtin_bswap64(x))
// Apple declares the last parameter of mincore as char * and has no
// posix_fadvise. A call has no model, but Clang has to read the unit around it.
int mincore(void *, unsigned long, unsigned char *) __asm("_mincore");
int posix_fadvise(int, long, long, int);
