/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "apng.h"
#include <stdlib.h>
#include <string.h>

static int decode(size_t cap, size_t slots)
{
    size_t n = 0, room = 4096;
    uint8_t *src = malloc(room);
    while (!feof(stdin)) {
        if (n == room) { room *= 2; src = realloc(src, room); }
        n += fread(src + n, 1, room - n, stdin);
        if (ferror(stdin)) abort();
    }
    uint8_t *rgba = malloc(cap + 2);
    size_t bytes = slots * sizeof(struct ApngFrame);
    struct ApngFrame *timing = slots ? malloc(bytes) : NULL;
    memset(rgba, 0xa7, cap + 2);
    if (timing) memset(timing, 0x5c, bytes);
    uint64_t info[5] = {73, 73, 73, 73, 73};
    bool planned = vive_apng_info(src, n, info, info + 1, info + 2, info + 3);
    if (!planned) for (size_t i = 0; i < 4; ++i) if (info[i] != 73) abort();
    bool ok = apng_decode(src, n, rgba + 1, cap, timing, slots, info + 4);
    if (ok) {
        if (!planned || info[4] > cap) abort();
        fwrite(info, sizeof info, 1, stdout);
        if (timing) fwrite(timing, sizeof *timing, info[2], stdout);
        fwrite(rgba + 1, 1, info[4], stdout);
    } else {
        if (info[4] != 73) abort();
        for (size_t i = 1; i <= cap; ++i) if (rgba[i] != 0xa7) abort();
        for (size_t i = 0; i < bytes; ++i) if (((uint8_t *)timing)[i] != 0x5c) abort();
    }
    if (rgba[0] != 0xa7 || rgba[cap+1] != 0xa7) abort();
    free(timing); free(rgba); free(src);
    return ok ? 0 : 1;
}

static int encode(void)
{
    uint64_t header[7], frame[9];
    if (fread(header, sizeof header, 1, stdin) != 1) abort();
    size_t count = header[3], poster_size = header[6];
    uint8_t *poster = poster_size ? malloc(poster_size) : NULL;
    if (poster_size && fread(poster, 1, poster_size, stdin) != poster_size) abort();
    struct ApngPatch *patches = calloc(count, sizeof *patches);
    for (size_t i = 0; i < count; ++i) {
        if (fread(frame, sizeof frame, 1, stdin) != 1) abort();
        struct ApngFrame f = {frame[0],frame[1],frame[2],frame[3],frame[4],frame[5],frame[6],frame[7],0,0};
        size_t size = frame[8];
        uint8_t *rgba = malloc(size);
        if (fread(rgba, 1, size, stdin) != size) abort();
        patches[i] = (struct ApngPatch){rgba,size,f};
    }
    bool ok = apng_encode(stdout, header[0], header[1], header[2], patches, count,
                          poster, poster_size, (unsigned)header[4], header[5]);
    for (size_t i = 0; i < count; ++i) free((void *)patches[i].rgba);
    free(patches); free(poster);
    return ok ? 0 : 1;
}

int main(int argc, char **argv)
{
    if (argc == 4 && !strcmp(argv[1], "decode")) return decode(strtoull(argv[2],NULL,10), strtoull(argv[3],NULL,10));
    if (argc == 2 && !strcmp(argv[1], "encode")) return encode();
    return 2;
}
