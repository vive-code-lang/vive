/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <limits.h>
#include <string.h>
#include "libavcodec/defs.h"
#include "libavformat/nal.h"
#include "libavutil/macros.h"
#include "libavutil/mem.h"

const uint8_t *stock_start(const uint8_t *, const uint8_t *);
const uint8_t *stock_mp4(const uint8_t *, const uint8_t *, int);
uint8_t *stock_rbsp(const uint8_t *, uint32_t, uint32_t *, int);
int stock_parse_buf(const uint8_t *, uint8_t **, int *);
int stock_create(NALUList *, const uint8_t *, int);
void stock_write(const NALUList *, AVIOContext *, const uint8_t *);

static int offset(const uint8_t *p, const uint8_t *base)
{
    return p ? (int)(p - base) : -1;
}

static int compare(const uint8_t *s, unsigned n, int denial)
{
    for (unsigned start = 0; start <= n; start++) {
        if (stock_start(s + start, s + n) != ff_nal_find_startcode(s + start, s + n))
            return 1;
        for (int width = 0; width <= 6; width++)
            if (offset(stock_mp4(s + start, s + n, width), s) !=
                offset(ff_nal_mp4_find_startcode(s + start, s + n, width), s))
                return 2;
    }
    for (int h = -1; h <= 5; h++) {
        uint32_t l = UINT32_MAX, r = UINT32_MAX;
        if (denial)
            av_max_alloc(1);
        uint8_t *a = stock_rbsp(s, n, &l, h), *b = ff_nal_unit_extract_rbsp(s, n, &r, h);
        av_max_alloc(INT_MAX);
        if (l != r || !!a != !!b || (a && memcmp(a, b, l + AV_INPUT_BUFFER_PADDING_SIZE)))
            return 3;
        av_free(a);
        av_free(b);
    }
    NALUList a = {0}, b = {0};
    if (denial)
        av_max_alloc(1);
    int x = stock_create(&a, s, n), y = ff_nal_units_create_list(&b, s, n);
    av_max_alloc(INT_MAX);
    if (x != y || a.nb_nalus != b.nb_nalus || a.nalus_array_size != b.nalus_array_size ||
        (a.nb_nalus && memcmp(a.nalus, b.nalus, a.nb_nalus * sizeof(*a.nalus))))
        return 4;
    if (x >= 0) {
        AVIOContext *a_io = NULL, *b_io = NULL;
        uint8_t *aw = NULL, *bw = NULL;
        if (avio_open_dyn_buf(&a_io) < 0 || avio_open_dyn_buf(&b_io) < 0)
            return 5;
        stock_write(&a, a_io, s);
        ff_nal_units_write_list(&b, b_io, s);
        x = avio_close_dyn_buf(a_io, &aw);
        y = avio_close_dyn_buf(b_io, &bw);
        if (x != y || (x && memcmp(aw, bw, x)))
            return 6;
        av_free(aw);
        av_free(bw);
    }
    av_free(a.nalus);
    av_free(b.nalus);
    int la = n, lb = n;
    uint8_t *pa = NULL, *pb = NULL;
    if (denial)
        av_max_alloc(1);
    x = stock_parse_buf(s, &pa, &la);
    y = ff_nal_parse_units_buf(s, &pb, &lb);
    av_max_alloc(INT_MAX);
    if (x != y || la != lb || !!pa != !!pb || (pa && memcmp(pa, pb, la)))
        return 7;
    av_free(pa);
    av_free(pb);
    return 0;
}

int main(void)
{
    uint8_t data[96 + AV_INPUT_BUFFER_PADDING_SIZE + 8] = {0};
    unsigned calls = 0;
    uint32_t state = 781908;
    for (unsigned i = 0; i < 4200; i++) {
        unsigned n = i < 1024 ? i % 24 : i % 96;
        uint8_t *p = data + (i % 8);
        for (unsigned j = 0; j < n; j++) {
            state = state * UINT32_C(1664525) + UINT32_C(1013904223);
            p[j] = (state >> 24) % 9 < 6 ? 0 : (state >> 5) % 6;
        }
        memset(p + n, 0, AV_INPUT_BUFFER_PADDING_SIZE);
        int e = compare(p, n, i % 17 == 0);
        if (e) {
            fprintf(stderr, "NAL comparison %u (length %u), operation %d\n", i, n, e);
            return 1;
        }
        calls++;
    }
    printf("%u buffers agreed on start codes, length prefixes, NAL lists, RBSP and dynamic AVIO output\n", calls);
    return 0;
}
