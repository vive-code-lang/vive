/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/golomb.h"
#include "libavcodec/mpegutils.h"
#include "syntax_adapter.h"

static H264SliceContext stock, surface;
static unsigned tests, refusals, seed = 0x3c6ef372;
static char diagnostic[128], expected[sizeof(diagnostic)];

static unsigned draw(void) { return seed = seed * 1664525 + 1013904223; }

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    vsnprintf(diagnostic, sizeof(diagnostic), fmt, args);
}

typedef struct {
    uint8_t data[1024 + AV_INPUT_BUFFER_PADDING_SIZE];
    int size;
} Payload;

static void append_bit(Payload *p, unsigned value)
{
    p->data[p->size >> 3] |= (value & 1) << (7 - (p->size & 7));
    p->size++;
}

static void append_ue(Payload *p, unsigned value)
{
    unsigned v = value + 1, leading = av_log2(v);
    for (unsigned i = 0; i < leading; i++)
        append_bit(p, 0);
    for (int i = leading; i >= 0; i--)
        append_bit(p, v >> i);
}

static void compare(Payload *p, int start, int mark, int idr, unsigned lists,
                    unsigned first, unsigned second, int field)
{
    H2645NAL nal = { .type = idr ? H264_NAL_IDR_SLICE : H264_NAL_SLICE };
    stock.list_count = surface.list_count = lists;
    stock.ref_count[0] = surface.ref_count[0] = first;
    stock.ref_count[1] = surface.ref_count[1] = second;
    stock.picture_structure = surface.picture_structure = field ? PICT_TOP_FIELD : PICT_FRAME;
    stock.max_pic_num = surface.max_pic_num = 1 << (4 + draw() % 13);
    stock.curr_pic_num = surface.curr_pic_num = draw() & (stock.max_pic_num - 1);
    stock.nb_mmco = surface.nb_mmco = stock.explicit_ref_marking = surface.explicit_ref_marking = -7;
    memset(stock.mmco, 0xc7, sizeof(stock.mmco));
    memcpy(surface.mmco, stock.mmco, sizeof(stock.mmco));
    memset(stock.ref_modifications, 0xac, sizeof(stock.ref_modifications));
    memcpy(surface.ref_modifications, stock.ref_modifications, sizeof(stock.ref_modifications));
    memset(stock.nb_ref_modifications, 0xef, sizeof(stock.nb_ref_modifications));
    memcpy(surface.nb_ref_modifications, stock.nb_ref_modifications, sizeof(stock.nb_ref_modifications));
    if (init_get_bits(&stock.gb, p->data, p->size) < 0)
        abort();
    skip_bits_long(&stock.gb, start);
    surface.gb = stock.gb;
    diagnostic[0] = 0;
    int a = mark ? ff_h264_decode_ref_pic_marking(&stock, &stock.gb, &nal, NULL)
                 : ff_h264_decode_ref_pic_list_reordering(&stock, NULL);
    strcpy(expected, diagnostic);
    diagnostic[0] = 0;
    int b = mark ? avc_decode_ref_pic_marking(&surface, &surface.gb, &nal, NULL)
                 : avc_decode_ref_pic_list_reordering(&surface, NULL);
    if (a != b || strcmp(expected, diagnostic) ||
        get_bits_count(&stock.gb) != get_bits_count(&surface.gb) ||
        stock.nb_mmco != surface.nb_mmco || stock.explicit_ref_marking != surface.explicit_ref_marking ||
        memcmp(stock.mmco, surface.mmco, sizeof(stock.mmco)) ||
        memcmp(stock.nb_ref_modifications, surface.nb_ref_modifications, sizeof(stock.nb_ref_modifications)) ||
        memcmp(stock.ref_modifications, surface.ref_modifications, sizeof(stock.ref_modifications))) {
        fprintf(stderr, "case %u: status %d/%d, bit %d/%d, MMCO count %d/%d\n%s%s",
                tests, a, b, get_bits_count(&stock.gb), get_bits_count(&surface.gb),
                stock.nb_mmco, surface.nb_mmco, expected, diagnostic);
        exit(1);
    }
    refusals += a < 0;
    tests++;
}

int main(void)
{
    av_log_set_callback(capture);
    for (int op = 0; op <= 8; op++) {
        for (unsigned arg = 14; arg <= 33; arg++) {
            Payload p = { 0 };
            append_bit(&p, 1);
            append_ue(&p, 5);                  /* One committed command before this entry. */
            append_ue(&p, op);
            if (op == 1 || op == 3) append_ue(&p, 91);
            if (op == 2 || op == 3 || op == 4 || op == 6) append_ue(&p, arg);
            append_ue(&p, 0);
            for (int field = 0; field < 2; field++)
                compare(&p, 0, 1, 0, 2, 3, 2, field);
        }
    }
    Payload full = { 0 };
    append_bit(&full, 1);
    for (int i = 0; i <= H264_MAX_MMCO_COUNT; i++)
        append_ue(&full, 5);
    compare(&full, 0, 1, 0, 1, 4, 0, 0);
    for (int i = 0; i < 16000; i++) {
        Payload p = { 0 };
        unsigned flags = draw();
        p.size = draw() >> 23;
        for (int j = 0; j < (p.size + 7) / 8; j++)
            p.data[j] = draw() >> 24;
        int skip = FFMIN(p.size, flags >> 16 & 7);
        for (int mark = 0; mark < 2; mark++)
            compare(&p, skip, mark, (flags & 15) == 0, (flags >> 4) % 3,
                    (flags >> 8) % 33, (flags >> 17) % 33, flags >> 31);
    }
    printf("%u marking/reordering scans matched stock, including %u refusals\n", tests, refusals);
    return 0;
}
