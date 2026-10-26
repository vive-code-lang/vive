/* Test observer only: compare stock decoder outputs with the checked Vive export.
 * No VLC decoding, coefficient rearrangement, or dequantization lives here. */
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "events.h"

extern bool vive_h264_cavlc(const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);
static uint64_t contexts[6], maxima[17], nonempty, maxlevel, blocks;
static const char *report;
static void write_counts(void) {
    FILE *f = fopen(report, "w");
    if (!f) abort();
    fprintf(f, "{\"blocks\":%" PRIu64 ",\"nonempty\":%" PRIu64 ",\"maximum_absolute_level\":%" PRIu64 ",\"context_counts\":[",
            blocks, nonempty, maxlevel);
    for (int i = 0; i < 6; i++) fprintf(f, "%s%" PRIu64, i ? "," : "", contexts[i]);
    fprintf(f, "],\"maximum_coefficient_counts\":{");
    for (int i = 0, seen = 0; i < 17; i++)
        if (maxima[i]) fprintf(f, "%s\"%d\":%" PRIu64, seen++ ? "," : "", i, maxima[i]);
    if (fprintf(f, "}}\n") < 0 || fclose(f)) abort();
}
static uint32_t read32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}
void entropy_observe(const uint8_t *src, int start, int end, int nc, int max,
                     int total, const int32_t raw[16]) {
    uint8_t output[68]; uint64_t next = UINT64_MAX;
    if (!report) {
        report = getenv("VIVE_CAVLC_COUNTS");
        if (!report || atexit(write_counts)) abort();
    }
    if (!vive_h264_cavlc(src, ((size_t)end + 7) / 8, start, end, nc, max,
                         output, sizeof output, &next) || next != (uint64_t)end || read32(output) != (uint32_t)total) {
        fprintf(stderr, "CAVLC boundary mismatch: start %d end %d next %" PRIu64 " nC %d max %d total %d\n", start,end,next,nc,max,total);
        abort();
    }
    for (int i=0; i<16; i++) {
        uint32_t got=read32(output+4+4*i); int64_t x=raw[i]; uint64_t magnitude = x<0 ? -x : x;
        if (got!=(uint32_t)raw[i]) {
            fprintf(stderr, "CAVLC level mismatch at scan index %d: start %d nC %d max %d expected %" PRId32 ", got %" PRId32 "\n",
                    i,start,nc,max,raw[i],(int32_t)got);
            abort();
        }
        if (magnitude>maxlevel) maxlevel=magnitude;
    }
    entropy_event(start,end,nc,max,total,raw);
    ++blocks; nonempty += !!total; ++maxima[max];
    ++contexts[nc==-1 ? 4 : nc==-2 ? 5 : nc<2 ? 0 : nc<4 ? 1 : nc<8 ? 2 : 3];
}
