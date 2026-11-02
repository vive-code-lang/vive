#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_entry(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return UINT64_C(1000000000)*t.tv_sec+t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const unsigned mode = strtoul(argv[1], NULL, 10), calls = strtoul(argv[2], NULL, 10);
    uint8_t src[4200], dst[4200];
    for (unsigned i=0; i<sizeof(src); ++i) { src[i]=(37*i+19)&255; dst[i]=0xa5; }
    uint64_t digest=0, written=UINT64_MAX;
    const uint64_t start=now();
    for (unsigned i=0; i<calls; ++i) {
        unsigned bank=i&15, shape=mode==9 ? (i>>4)%8 : mode, w=shape%4+1;
        unsigned n=w*(shape<4 ? bank+1 : 1024+bank);
        unsigned m=n+(bank&1), bits=w*8, offset=bank&3;
        if (mode==8) {
            switch (bank%3) {
                case 0: w=3; n=7; m=9; bits=24; break;
                case 1: n=32; m=31; bits=16; break;
                default: n=16; m=16; bits=12;
            }
        }
        bool ok=vive_entry(src+offset,n,dst+offset,m,bits,&written);
        if (ok != (mode!=8)) return 1;
        digest+=written+dst[offset+n/2]+ok;
    }
    printf("%" PRIu64 " %" PRIu64 "\n",now()-start,digest);
    return 0;
}
