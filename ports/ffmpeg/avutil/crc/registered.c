/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run this public API client against independent stock and registered builds. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/crc.h"

static uint8_t data[1040];
static const uint32_t seeds[] = { 0, 1, 0x12345678, 0xffffffff };
static const unsigned lengths[] = { 0,1,2,3,4,5,7,8,15,16,17,31,32,33,63,64,65,127,128,129,257,1023 };

static void words(const void *v, size_t len)
{
    if (fwrite(v, 1, len, stdout) != len) exit(2);
}

static void checksums(const AVCRC *table, unsigned shape)
{
    for (unsigned off = 0; off < 4; off++)
        for (unsigned i = 0; i < sizeof(lengths)/sizeof(*lengths); i++)
            for (unsigned j = 0; j < sizeof(seeds)/sizeof(*seeds); j++) {
                unsigned n = lengths[i], cut = n / 3;
                const uint8_t *buf = data + off;
                uint32_t result[] = { shape, off, n, seeds[j],
                    av_crc(table, seeds[j], buf, n),
                    av_crc(table, av_crc(table, seeds[j], buf, cut), buf + cut, n - cut) };
                words(result, sizeof(result));
            }
}

static int exercise(const char *cpu, const char *which)
{
    AVCRC custom[1024];
    av_force_cpu_flags(!strcmp(cpu, "software") ? 0 : -1);
    uint32_t value = 1259;
    for (unsigned i = 0; i < sizeof(data); i++) {
        value = 1664525u * value + 1013904223u;
        data[i] = value >> 24;
    }
    if (!strcmp(which, "builtins")) {
        if (av_crc_get_table(-1) || av_crc_get_table(AV_CRC_MAX)) return 3;
        for (int id = 0; id < AV_CRC_MAX; id++) {
            const AVCRC *ctx = av_crc_get_table(id);
            if (!ctx || ctx != av_crc_get_table(id)) return 4;
            words(ctx, ctx[0] == 5 ? 4 : ctx[0] ? 68 : ctx[256] ? 1028 : sizeof(custom));
            checksums(ctx, id);
        }
        return 0;
    }
    if (!strcmp(which, "invalid")) {
        const int sizes[] = {-1,0,1,1024,1027,1029,4095,4097};
        for (unsigned i = 0; i < sizeof(sizes)/sizeof(*sizes); i++) {
            memset(custom, 0x91, sizeof(custom));
            int result = av_crc_init(custom, 0, 16, 0x8005, sizes[i]);
            words(&result, sizeof(result)); words(custom, sizeof(custom));
        }
        for (int bits = 0; bits <= 33; bits++) {
            if (bits == 32) continue;
            memset(custom, 0x91, sizeof(custom));
            int result = av_crc_init(custom, 1, bits, 0xffffffff, sizeof(custom));
            words(&result, sizeof(result)); words(custom, sizeof(custom));
        }
        return 0;
    }
    unsigned shape = 0;
    for (int bits = 8; bits <= 32; bits++) {
        uint32_t mask = UINT32_MAX >> (32 - bits);
        uint32_t polys[] = { 0, 1, (mask >> 1) + 1, mask, 0xad929d47 & mask };
        for (unsigned i = 0; i < sizeof(polys)/sizeof(*polys); i++)
            for (int reflected = 0; reflected <= 1; reflected++)
                for (unsigned k = 0; k < 2; k++, shape++) {
                    memset(custom, 0x91, sizeof(custom));
                    if (av_crc_init(custom, reflected, bits, polys[i], k ? 4096 : 1028) < 0) return 5;
                    if (!strcmp(which, "tables")) words(custom, sizeof(custom));
                    else if (!strcmp(which, "custom")) checksums(custom, shape);
                    else return 2;
                }
    }
    return 0;
}


int main(int argc, char **argv)
{
    if (argc == 3) return exercise(argv[1], argv[2]);
    if (argc != 1) return 2;
    const char *modes[] = { "software", "native" };
    const char *cases[] = { "tables", "invalid", "builtins", "custom" };
    for (unsigned m = 0; m < 2; m++)
        for (unsigned i = 0; i < 4; i++) {
            int result = exercise(modes[m], cases[i]);
            if (result) return result;
        }
    return 0;
}
