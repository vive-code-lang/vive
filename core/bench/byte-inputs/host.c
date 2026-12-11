#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stddef.h>
#include <string.h>
extern bool vive_aliases(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
extern bool vive_lifetime(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_walk(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_window_at(const uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_literal_at(uint64_t, uint64_t *);
extern bool vive_literal_window(uint8_t *, size_t, uint64_t, uint64_t *);
int main(void) {
    uint8_t data[12] = {1,2,3,4,5,6,7,8,9,10,11,12};
    uint8_t saved[12]; uint64_t n=0;
    if (!vive_aliases(data,5,data+5,4,&n) || n!=543 || data[5]!=8) return 1;
    memcpy(saved,data,sizeof(data));n=12345;
    if (vive_aliases(data,5,data+4,4,&n) || n!=12345 || memcmp(saved,data,sizeof(data))) return 2;
    if (!vive_lifetime(data,5,1,2,&n) || n!=7) return 3;
    if (!vive_lifetime(data,5,3,0,&n) || n!=5) return 4;
    n=12345;if (vive_lifetime(data,5,2,2,&n) || n!=12345) return 5;
    uint8_t window[] = {9,8,7,6,5};
    if (!vive_walk(window,5,2,&n) || n!=12 || memcmp(window,(uint8_t[]){2,1,173,6,5},5)) return 6;
    n=12345;
    if (vive_walk(window,2,4,&n) || n!=12345 || memcmp(window,(uint8_t[]){4,3,173,6,5},5)) return 7;
    const uint8_t fixed[] = {3,5,7,9,11};
    if (!vive_window_at(fixed,5,1,&n) || n!=1298) return 8;
    n=12345;
    if (vive_window_at(fixed,5,2,&n) || vive_window_at(fixed,3,0,&n) ||
        vive_window_at(fixed,5,UINT64_MAX,&n) || vive_window_at(NULL,0,0,&n) || n!=12345) return 9;
    if (!vive_literal_at(0,&n) || n!=UINT64_C(0x22a9c3ff0023203c)) return 10;
    if (!vive_literal_at(1,&n) || n!=UINT64_C(0x5c22a9c3ff002320)) return 11;
    if (vive_literal_at(2,&n) || n!=UINT64_C(0x5c22a9c3ff002320)) return 12;
    if (!vive_literal_window(data,1,2,&n) || data[0]!=0xa9 || n!=0xa9) return 13;
    if (vive_literal_window(data,1,3,&n) || data[0]!=0xa9 || n!=0xa9) return 14;
    puts("shared reads, overlapping read windows, disjoint writes, returned slices, recursive windows, fixed extents and refusal prefix passed");
}
