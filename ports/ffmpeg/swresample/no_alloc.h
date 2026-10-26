/* Test-only allocator hooks. Every checked sample kernel is allocation-free. */
#include <stdlib.h>
#define VV_MALLOC(n) (abort(), (void *)0)
#define VV_CALLOC(n,s) (abort(), (void *)0)
#define VV_REALLOC(p,n) (abort(), (void *)0)
#define VV_FREE(p) abort()
