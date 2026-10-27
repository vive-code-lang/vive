/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

/* Compile the pinned, unmodified static scanner in this test translation unit. */
#define ff_mpeg4_unpack_bframes_bsf original_scan_registration
#include "libavcodec/bsf/mpeg4_unpack_bframes.c"
#include "unpack_vive.h"

static uint8_t *guard;
static unsigned long cases;

static int compare(const uint8_t *input, int size)
{
    int marker = -1, vops = 0, second = -1;
    uint64_t m, n, s;
    scan_buffer(input, size, &marker, &vops, &second);
    /* End the legal input exactly at an inaccessible page for the checked call. */
    uint8_t *view = guard - size;
    memcpy(view, input, size);
    ++cases;
    if (!vive_unpack_scan(view, size, &m, &n, &s) ||
        m != (uint64_t)(marker < 0 ? size : marker) || n != (uint64_t)vops ||
        s != (uint64_t)(second < 0 ? size : second)) {
        fprintf(stderr, "case %lu, size %d: stock %d %d %d, checked %"PRIu64" %"PRIu64" %"PRIu64"\n",
                cases, size, marker, vops, second, m, n, s);
        return 0;
    }
    return 1;
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 1;
    size_t capacity = 1 << 20, page = sysconf(_SC_PAGESIZE);
    uint8_t *map = mmap(NULL, capacity + page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || mprotect(map + capacity, page, PROT_NONE) < 0)
        return 2;
    guard = map + capacity;
    uint8_t *input = av_mallocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    static const uint8_t alphabet[] = {0, 1, 0xb2, 0xb6, 'p'};
    int limit = 1;
    for (int size = 0; size <= 7; ++size) {
        for (int code = 0; code < limit; ++code) {
            int digits = code;
            for (int i = 0; i < size; ++i, digits /= 5)
                input[i] = alphabet[digits % 5];
            if (!compare(input, size))
                return 3;
        }
        limit *= 5;
    }
    for (int start = 0; start < 12; ++start) {
        for (int length = 0; length <= 260; ++length) {
            memset(input, 0x45, 1024);
            memcpy(input + start, "\0\0\1\xb2", 4);
            memcpy(input + start + 4 + length, "p\0\0\0\1\xb6\0\0\1\xb6", 10);
            if (!compare(input, start + length + 14))
                return 4;
        }
    }
    unsigned long synthetic = cases;
    FILE *corpus = fopen(argv[1], "rb");
    if (!corpus)
        return 5;
    uint32_t size;
    while (fread(&size, sizeof(size), 1, corpus) == 1) {
        if (size > capacity || fread(input, 1, size, corpus) != size || !compare(input, size))
            return 6;
    }
    fclose(corpus);
    printf("synthetic=%lu original=%lu\n", synthetic, cases - synthetic);
    munmap(map, capacity + page);
    av_free(input);
    return 0;
}
