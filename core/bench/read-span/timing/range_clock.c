#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

bool vive_mix(const uint64_t *, size_t, const uint64_t *, size_t, const uint8_t *, size_t,
              uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);

bool vive_frame(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                uint64_t, uint64_t *, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    unsigned mode = (unsigned)strtoul(argv[1], NULL, 10);
    size_t calls = strtoull(argv[2], NULL, 10);
    uint64_t words[65];
    for (size_t i=0; i<65; ++i) words[i] = i * 19 + 7;
    uint8_t bytes[2] = {37, 0};
    uint64_t digest=0, start=now();
    for (size_t i=0; i<calls; ++i) {
        const uint64_t *p=words + (i & 31), *q=p + 1;
        uint8_t *dst = mode == 1 ? (uint8_t *)(p+3)-1 : bytes+1;
        size_t n = mode == 2 ? SIZE_MAX : 3;
        uint64_t first=UINT64_MAX, length=UINT64_MAX;
        bool ok;
        if (mode < 3) {
            ok = vive_mix(p,n,q,2,bytes,1,dst,1,0,&first,&length);
        } else {
            uint64_t *second = mode == 4 ? &first : &length;
            ok = vive_frame(bytes,1,bytes+1,1,i & 255,mode == 5 ? 0 : 48000,16,i & 31,&first,second);
        }
        digest = 33*digest + first + 3*length + 17*ok + bytes[1];
    }
    printf("%" PRIu64 " %" PRIu64 "\n",now()-start,digest);
}
