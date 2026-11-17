/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavcodec/h261_parser.c"
#include "libavcodec/h263_parser.c"
#include <vive_short_picture_parser.h>

static void write_bits(uint8_t *data, int at, int width, unsigned value)
{
    for (int i = 0; i < width; i++) {
        uint8_t mask = 128 >> ((at + i) & 7);
        uint8_t *p = data + ((at + i) >> 3);
        *p = (*p & ~mask) | ((value >> (width - i - 1) & 1) ? mask : 0);
    }
}

int main(void)
{
    unsigned comparisons = 0, cross_chunk = 0;
    uint32_t random = 81412;
    for (unsigned sample = 0; sample < 1024; sample++) {
        unsigned h263 = sample & 1, bits = h263 ? 22 : 20, marker = h263 ? 32 : 16;
        uint8_t data[32 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        for (unsigned j = 0; j < 32; j++) {
            random = 1664525 * random + 1013904223;
            data[j] = random >> 24;
        }
        unsigned start = (sample >> 1) & 15;
        write_bits(data, start, bits, marker);
        write_bits(data, start + 24 + (sample % 47), bits, marker);
        write_bits(data, (sample >> 2) % 8 + 160, bits, marker);
        for (unsigned chunk = 1; chunk < 13; chunk++) {
            ParseContext p = { .state = sample & 4 ? random : UINT32_MAX,
                               .frame_start_found = (sample & 16) != 0 };
            for (unsigned at = 0; at < 32; at += chunk) {
                unsigned n = FFMIN(chunk, 32 - at);
                uint64_t history, found, boundary;
                if (!vive_short_picture_end(data + at, n, p.state, p.frame_start_found,
                                            h263, &history, &found, &boundary))
                    return 1;
                int next = h263 ? h263_find_frame_end(&p, data + at, n)
                                : h261_find_frame_end(&p, NULL, data + at, n);
                if (next != (int32_t)boundary || p.state != history || p.frame_start_found != found) {
                    fprintf(stderr, "sample %u, byte %u, chunk %u: boundary %d/%d, state %x/%x\n",
                            sample, at, n, next, (int32_t)boundary, p.state, (unsigned)history);
                    return 1;
                }
                comparisons++;
                cross_chunk += next < 0 && next != END_NOT_FOUND;
            }
        }
    }
    printf("%u matching scan states, including %u cross-chunk picture boundaries\n", comparisons, cross_chunk);
    return 0;
}
