/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/h264_cavlc.c"

typedef struct Call {
    int cursor, index, count;
    ptrdiff_t destination, scan, matrix;
} Call;

typedef struct Fixture {
    H264Context h;
    H264SliceContext sl;
    uint32_t mb_type;
    int8_t qp;
    uint16_t cbp;
    uint8_t nnz[1][48];
    Call calls[52];
    int count, fail, log_qp, log_cursor;
    char message[96];
} Fixture;

static Fixture a, b, *active;
static SPS sps;
static PPS pps;
static uint32_t seed = 0x9172ac;
static unsigned cases, refusals, reads;

static unsigned draw(void)
{
    seed = 1664525U * seed + 1013904223U;
    return seed >> 8;
}

static void capture(void *opaque, int level, const char *format, va_list args)
{
    vsnprintf(active->message, sizeof(active->message), format, args);
    active->log_qp = active->sl.qscale;
    active->log_cursor = get_bits_count(&active->sl.gb);
}

static int observed_coefficients(const H264Context *h, H264SliceContext *sl, GetBitContext *gb,
                                 int16_t *block, int index, const uint8_t *scan,
                                 const uint32_t *weights, int count)
{
    Fixture *f = active;
    Call *call = &f->calls[f->count++];
    call->cursor = get_bits_count(gb);
    call->index = index;
    call->count = count;
    call->destination = (char *)block - (char *)sl;
    call->scan = scan == ff_h264_chroma_dc_scan ? -1 : scan == ff_h264_chroma422_dc_scan ? -2 :
                 (ptrdiff_t)((uintptr_t)scan - (uintptr_t)h);
    call->matrix = weights ? (char *)weights - (char *)&pps : -1;
    skip_bits_long(gb, 1 + index % 3);
    int value = (f->count * 5 + index * 3 + count) % (count + 1);
    sl->non_zero_count_cache[scan8[index]] = value;
    if (h->pixel_shift)
        ((int32_t *)block)[0] += value + 1;
    else
        block[0] += value + 1;
    return f->count == f->fail ? -1 : 0;
}

#include "stock_tail.h"
#include "avc_cavlc_residual_adapter.h"
#undef decode_residual

typedef struct Bits {
    uint8_t data[160];
    int position;
} Bits;

static void bit(Bits *b, unsigned v)
{
    b->data[b->position >> 3] |= (v & 1) << (7 - (b->position & 7));
    b->position++;
}

static void ue(Bits *b, unsigned n)
{
    n++;
    int width = 1;
    for (unsigned t = n; t >>= 1;)
        width++;
    for (int i = 1; i < width; ++i)
        bit(b, 0);
    for (int i = width - 1; i >= 0; --i)
        bit(b, n >> i);
}

static void init(Fixture *f, const Bits *bits, int start, int format, int depth, int qp, int failure)
{
    f->h.ps.sps = &sps; f->h.ps.pps = &pps;
    f->h.cur_pic.mb_type = &f->mb_type; f->h.cur_pic.qscale_table = &f->qp;
    f->h.cbp_table = &f->cbp; f->h.non_zero_count = f->nnz;
    f->h.chroma_y_shift = format == 1;
    f->h.pixel_shift = depth > 8;
    f->sl.qscale = qp;
    f->sl.chroma_qp[0] = 17; f->sl.chroma_qp[1] = 19;
    f->sl.mb_xy = 0; f->sl.mb_x = 3; f->sl.mb_y = 7;
    f->mb_type = 0x1234;
    f->sl.cbp = f->cbp = 0x593;
    f->qp = 43;
    f->count = f->log_cursor = f->log_qp = 0; f->fail = failure;
    f->message[0] = 0;
    memset(f->calls, 0, sizeof(f->calls));
    memset(f->sl.mb_luma_dc, 0x63, sizeof(f->sl.mb_luma_dc));
    memset(f->sl.mb, 0x22, sizeof(f->sl.mb));
    memset(f->sl.non_zero_count_cache, 0x31, sizeof(f->sl.non_zero_count_cache));
    memset(f->nnz, 0x52, sizeof(f->nnz));
    if (init_get_bits8(&f->sl.gb, bits->data, 64) < 0)
        abort();
    skip_bits_long(&f->sl.gb, start);
}

static void compare(int format, int depth, int kind, int code, unsigned pattern, int allow, int large,
                    int qp, int delta, int failure)
{
    Bits bits = {0};
    int start = draw() % 8;
    unsigned type = kind == 0 ? MB_TYPE_16x16 | MB_TYPE_P0L0 :
                    kind == 1 ? MB_TYPE_INTRA4x4 : MB_TYPE_INTRA16x16;
    if (draw() & 1)
        type |= MB_TYPE_INTERLACED;
    if (kind == 1 && large)
        type |= MB_TYPE_8x8DCT; /* selected by intra prediction */
    for (int i = 0; i < start; ++i)
        bit(&bits, draw());
    if (kind != 2)
        ue(&bits, code);
    unsigned cbp = pattern;
    if (kind != 2 && code <= (format == 1 || format == 2 ? 47 : 15)) {
        if (format == 1 || format == 2)
            cbp = kind ? ff_h264_golomb_to_intra4x4_cbp[code] : ff_h264_golomb_to_inter_cbp[code];
        else
            cbp = kind ? golomb_to_intra4x4_cbp_gray[code] : golomb_to_inter_cbp_gray[code];
    }
    if (allow && (cbp & 15) && !kind)
        bit(&bits, large);
    ue(&bits, delta > 0 ? 2 * delta - 1 : -2 * delta);
    sps.chroma_format_idc = format; sps.bit_depth_luma = depth;
    init(&a, &bits, start, format, depth, qp, failure);
    init(&b, &bits, start, format, depth, qp, failure);
    active = &a;
    int old = stock_tail(&a.h, &a.sl, type, pattern, allow);
    active = &b;
    int got = ff_vive_cavlc_residual(&b.h, &b.sl, type, pattern, allow);
    if (old != got || a.count != b.count || memcmp(a.calls, b.calls, a.count * sizeof(Call)) ||
        a.mb_type != b.mb_type || a.qp != b.qp || a.cbp != b.cbp || a.sl.cbp != b.sl.cbp ||
        a.sl.qscale != b.sl.qscale || memcmp(a.sl.chroma_qp, b.sl.chroma_qp, sizeof(a.sl.chroma_qp)) ||
        get_bits_count(&a.sl.gb) != get_bits_count(&b.sl.gb) || strcmp(a.message, b.message) ||
        a.log_cursor != b.log_cursor || a.log_qp != b.log_qp || memcmp(a.nnz, b.nnz, sizeof(a.nnz)) ||
        memcmp(a.sl.non_zero_count_cache, b.sl.non_zero_count_cache, sizeof(a.sl.non_zero_count_cache)) ||
        memcmp(a.sl.mb_luma_dc, b.sl.mb_luma_dc, sizeof(a.sl.mb_luma_dc)) ||
        memcmp(a.sl.mb, b.sl.mb, sizeof(a.sl.mb))) {
        fprintf(stderr, "case %u fmt=%d depth=%d kind=%d code=%d pattern=%u qp=%d delta=%d fail=%d: "
                "status %d/%d, calls %d/%d, cursor %d/%d, cbp %u/%u\n", cases, format, depth, kind,
                code, pattern, qp, delta, failure, old, got, a.count, b.count,
                get_bits_count(&a.sl.gb), get_bits_count(&b.sl.gb), a.cbp, b.cbp);
        exit(1);
    }
    ++cases; refusals += old < 0; reads += a.count;
}

int main(void)
{
    av_log_set_callback(capture);
    for (int i = 0; i < 6; ++i) {
        pps.dequant4_coeff[i] = pps.dequant4_buffer[i];
        pps.dequant8_coeff[i] = pps.dequant8_buffer[i];
    }
    for (int i = 0; i <= QP_MAX_NUM; ++i) {
        pps.chroma_qp_table[0][i] = i / 2; pps.chroma_qp_table[1][i] = (i + 1) / 2;
    }
    const int patterns[] = {0, 15, 16, 31, 32, 47};
    const int changes[] = {0, 1, -1, 17, -23, 52, -52, 200, -200};
    for (int f = 0; f < 4; ++f)
        for (int kind = 0; kind < 3; ++kind)
            for (int code = 0; code <= 49; ++code)
                for (int round = 0; round < 16; ++round) {
                    int depth = 8 + draw() % 7;
                    int max_qp = 51 + 6 * (depth - 8);
                    int qp = round % 5 == 0 ? 0 : draw() % (max_qp + 1);
                    compare(f, depth, kind, code, patterns[code % 6], round & 1, round >> 1 & 1,
                            qp, changes[round % 9], round >= 9 ? 1 + (draw() % 53) : 0);
                }
    printf("%u residual schedules, %u block calls and %u refused tails match stock\n", cases, reads, refusals);
}
