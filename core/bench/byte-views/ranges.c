/* Check the flat-address ABI arithmetic without dereferencing synthetic addresses. */
#include "vive_core.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>

static size_t comparisons, admitted;
static void check(uintptr_t a, size_t n, uintptr_t b, size_t m) {
    typedef unsigned __int128 Wide;
    const Wide limit = (Wide)UINTPTR_MAX + 1;
    bool fit = (!n || (a && (Wide)a + n <= limit)) && (!m || (b && (Wide)b + m <= limit));
    bool disjoint = !n || !m || (Wide)a + n <= b || (Wide)b + m <= a;
    const void *x = (const void *)a, *y = (const void *)b;
    bool actual = vv_byte_range_valid(x,n) && !vv_byte_ranges_overlap(x,n,y,m) && vv_byte_range_valid(y,m);
    assert(actual == (fit && disjoint));
    if (fit) assert(vv_byte_ranges_overlap(x,n,y,m) == !disjoint);
    ++comparisons;
    admitted += actual;
}

static uint64_t next(uint64_t *state) {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

int main(void) {
    _Alignas(16) uint64_t results[2];
    unsigned char *bytes = (unsigned char *)results;
    assert(!vv_byte_ranges_overlap(&results[0], 8, &results[1], 8));
    assert(vv_byte_ranges_overlap(&results[1], 8, &results[1], 8));
    assert(vv_byte_ranges_overlap(bytes, 8, bytes + 1, 8));
    assert(vv_byte_ranges_overlap(bytes, 3, bytes + 1, 3));
    assert(vv_byte_ranges_overlap(bytes + 4, 4, bytes, 8));
    const uintptr_t mid = UINTPTR_MAX / 2 + 1;
    const uintptr_t edge[] = {0,1,2,7,8,9,mid-1,mid,mid+1,UINTPTR_MAX-8,UINTPTR_MAX-7,UINTPTR_MAX-1,UINTPTR_MAX};
    size_t len = sizeof edge / sizeof *edge;
    for (size_t i=0; i<len; ++i) for (size_t j=0; j<len; ++j)
        for (size_t k=0; k<len; ++k) for (size_t l=0; l<len; ++l)
            check(edge[i],edge[j],edge[k],edge[l]);
    uint64_t state=0x2c77020;
    for (size_t i=0; i<25000; ++i) {
        uintptr_t a=next(&state), b=next(&state);
        size_t n=next(&state), m=next(&state);
        check(a,n,b,m);
        /* Force nonempty valid endpoints and adjacent, barely overlapping and reversed pairs. */
        n = n % 1048576 + 1; m = m % 1048576 + 1;
        a >>= 1;
        check(a,n,a+n,m);
        check(a,n,a+n-1,m);
        check(a+n,m,a,n);
    }
    printf("%zu address-range comparisons (%zu admitted) agree with a wide-integer oracle.\n",comparisons,admitted);
}
