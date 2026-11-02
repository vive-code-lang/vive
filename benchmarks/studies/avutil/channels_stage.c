/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include "libavutil/channel_layout.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t cpu_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    static const char *const known[] = { "FL", "FR", "FC", "LFE", "SL", "SR", "TFL", "TBR",
                                          "DL", "WR", "LFE2", "TSL", "BFC", "SSR", "BIL", "BIR" };
    static const char *const custom[] = { "AMBI0", "AMBI7", "AMBI0x3ff", "AMBI1024", "AMBIjunk", "AMBI-1", "AMBI0311", "AMBI+8",
                                           "USR63", "USR0", "USR-1", "USR0x123", "USR4294967296", "USR09", "USR", "USR+022" };
    static const int channels[] = { 0, 1, 2, 3, 9, 10, 12, 17, 29, 32, 35, 36, 38, 42, 61, 62 };
    static const int others[] = { -1, -100, INT32_MIN, INT32_MAX, 18, 63, 100, 511,
                                   512, 768, 1024, 1025, 1536, 2047, 2048, 10000 };
    if (argc != 3)
        return 2;
    const char *mode = argv[1];
    unsigned n = strtoul(argv[2], NULL, 10);
    unsigned result = 0;
    uint64_t start = cpu_ns();
    if (!strcmp(mode, "parse-known") || !strcmp(mode, "parse-numeric")) {
        const char *const *names = !strcmp(mode, "parse-known") ? known : custom;
        for (unsigned i = 0; i < n; i++)
            result += (unsigned)av_channel_from_string(names[i & 15]);
    } else {
        int describe = !strcmp(mode, "describe-known") || !strcmp(mode, "describe-other");
        const int *ids = !strcmp(mode, "render-known") || !strcmp(mode, "describe-known") ? channels : others;
        for (unsigned i = 0; i < n; i++) {
            char text[48];
            int count = describe ? av_channel_description(text, sizeof(text), ids[i & 15])
                                 : av_channel_name(text, sizeof(text), ids[i & 15]);
            result += (unsigned)count + (unsigned char)text[0] + (unsigned char)text[count - 2];
        }
    }
    printf("%s %u %u %" PRIu64 "\n", mode, n, result, cpu_ns() - start);
}
