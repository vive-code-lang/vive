/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavcodec/cbs_h266.c"
#include "syntax_member.h"

static void trace(int at, int n, const char *field, const int *subs, int64_t value)
{
    printf("%d:%d:%s:%"PRId64, at, n, field, value);
    if (subs) for (int i = 1; i <= subs[0]; i++) printf(":%d", subs[i]);
    putchar('\n');
}

static void read_trace(void *ctx, GetBitContext *g, int n, const char *field, const int *subs, int64_t value)
{ trace(get_bits_count(g), n, field, subs, value); }
static void write_trace(void *ctx, PutBitContext *p, int n, const char *field, const int *subs, int64_t value)
{ trace(put_bits_count(p), n, field, subs, value); }
static void diagnostic(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR) vprintf(fmt, args);
}

static void values(const uint8_t *base, const FFViveCBSMember *desc, size_t size)
{
    unsigned count = 0;
    const uint8_t *p = base + desc->offset;
    for (size_t b = 0; b < size; b += desc->size) {
        uint64_t value = ffv_cbs_member_load(p + b, desc);
        if (value) {
            if (!count++) printf("%s", desc->label);
            printf(" %zu:%"PRIu64, b / desc->size, value);
        }
    }
    if (count) putchar('\n');
}

static void raw(const H266RawPPS *p)
{
    /* Serialize observed values, so local C offsets and field widths can
     * differ across controls without concealing a changed value. */
#define DUMP_H266RawSPS(rank, name, t, member, label)
#define DUMP_H266RawPPS(rank, name, t, member, label) do { \
    static const FFViveCBSMember desc = FFV_CBS_MEMBER##rank(t, member, label); \
    values((const uint8_t *)p, &desc, sizeof(p->member)); \
} while (0);
#define VPQ_MEMBER0(name,t,m,l) DUMP_##t(0,name,t,m,l)
#define VPQ_MEMBER1(name,t,m,l) DUMP_##t(1,name,t,m,l)
#define VPQ_MEMBER2(name,t,m,l) DUMP_##t(2,name,t,m,l)
#include "vvc_pps_members.inc"
#undef VPQ_MEMBER0
#undef VPQ_MEMBER1
#undef VPQ_MEMBER2
#undef DUMP_H266RawPPS
#undef DUMP_H266RawSPS
    printf("extension %zu %d\n", p->extension_data.bit_length, !!p->extension_data.data_ref);
    if (p->extension_data.data) fwrite(p->extension_data.data, 1, (p->extension_data.bit_length + 7) / 8, stdout);
}

static void write_pps(CodedBitstreamContext *c, H266RawPPS *p, size_t room)
{
    uint8_t *bytes = av_mallocz(room + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    init_put_bits(&pb, bytes, room);
    int ret = cbs_h266_write_pps(c, &pb, p);
    int bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    printf("write %zu %d %d\n", room, ret, bits);
    fwrite(bytes, 1, (bits + 7) / 8, stdout);
    av_free(bytes);
}

static int read_pps(CodedBitstreamContext *c, const uint8_t *data, int bytes)
{
    int full = bytes * 8;
    H266RawPPS *p = av_mallocz(sizeof(*p));
    if (!p) return 1;
    for (int limit = 0; limit <= full; ) {
        GetBitContext g;
        init_get_bits(&g, data, limit);
        int status = cbs_h266_read_pps(c, &g, p);
        printf("read %d %d %d\n", limit, status, get_bits_count(&g));
        raw(p);
        if (limit == full && !status) {
            int capacities[] = {0, 1, 2, 5, bytes / 2, bytes + 16};
            for (int j = 0; j < FF_ARRAY_ELEMS(capacities); j++)
                write_pps(c, p, capacities[j]);
            p->pps_no_pic_partition_flag = 1;
            p->pps_num_exp_tile_columns_minus1 = 7;
            write_pps(c, p, bytes + 16);
        }
        av_buffer_unref(&p->extension_data.data_ref);
        if (limit == full) break;
        memset(p, 0, sizeof(*p));
        limit = FFMIN(full, limit + (limit < 36 ? 1 : FFMAX(1, full / 19)));
    }
    av_free(p);
    return 0;
}

static void unsigned_code(PutBitContext *p, uint32_t n)
{
    int lead = av_log2(n + 1);
    if (lead) put_bits(p, lead, 0);
    put_bits(p, lead + 1, n + 1);
}

static void signed_code(PutBitContext *p, int n)
{
    unsigned_code(p, n > 0 ? 2 * n - 1 : -2 * n);
}

enum Geometry { WINDOW, MANY_ROWS, RECTANGLES, REPEATED_TILE };

/* Build each PPS wire directly so the native writer cannot hide bad input. */
static void geometry(CodedBitstreamContext *c, enum Geometry kind)
{
    CodedBitstreamH266Context *priv = c->priv_data;
    H266RawSPS *s = av_refstruct_allocz(sizeof(*s));
    H266RawPPS *pps = av_mallocz(sizeof(*pps));
    uint8_t input[512 + AV_INPUT_BUFFER_PADDING_SIZE] = {0}, encoded[512] = {0};
    const int grid = kind >= RECTANGLES, partitioned = kind != WINDOW;
    const unsigned width = grid ? 64 : kind == MANY_ROWS ? 32 : 8192;
    const unsigned height = grid ? 64 : 257 * 32;
    s->sps_pic_width_max_in_luma_samples = width;
    s->sps_pic_height_max_in_luma_samples = height;
    s->sps_ref_pic_resampling_enabled_flag = 1;
    s->sps_subpic_width_minus1[0] = width / 32 - 1;
    s->sps_subpic_height_minus1[0] = height / 32 - 1;
    av_refstruct_unref(&priv->sps[0]);
    priv->sps[0] = s;
    PutBitContext pb;
    init_put_bits(&pb, input, 512);
    put_bits(&pb, 16, (VVC_PPS_NUT << 3) | 1);
    put_bits(&pb, 11, 0); /* two ids and mixed NAL flag */
    unsigned_code(&pb, width);
    unsigned_code(&pb, height);
    put_bits(&pb, 1, 0); /* inherited conformance window */
    put_bits(&pb, 1, !partitioned);
    if (!partitioned) {
        signed_code(&pb, -65000); signed_code(&pb, -33001);
        signed_code(&pb, -70000); signed_code(&pb, -67003);
    }
    put_bits(&pb, 1, 0); /* output flag */
    put_bits(&pb, 1, !partitioned);
    put_bits(&pb, 1, 0); /* subpicture id mapping */
    if (partitioned) {
        int last_row = kind == MANY_ROWS ? 256 : 0;
        put_bits(&pb, 2, 0); /* 32-sample CTU */
        unsigned_code(&pb, 0);
        unsigned_code(&pb, last_row);
        unsigned_code(&pb, 0); /* repeated one-CTU columns */
        for (int i = 0; i <= last_row; i++) unsigned_code(&pb, 0);
        put_bits(&pb, 1, 0); /* across tiles */
        put_bits(&pb, 1, 1); /* rectangular slices */
        put_bits(&pb, 1, !grid); /* one slice per subpicture */
        if (grid) {
            unsigned_code(&pb, 2); /* three slices */
            put_bits(&pb, 1, 1); /* explicit tile deltas */
            unsigned_code(&pb, 0); unsigned_code(&pb, 0); /* tile 0 */
            signed_code(&pb, kind == REPEATED_TILE ? 0 : 1);
            if (kind == REPEATED_TILE) unsigned_code(&pb, 0); /* tile 0 again */
            unsigned_code(&pb, 0); /* one-row second slice */
            signed_code(&pb, kind == REPEATED_TILE ? 2 : 1); /* last slice covers tiles 2 and 3 */
        }
        put_bits(&pb, 1, 0); /* across slices */
    }
    put_bits(&pb, 1, 0); /* cabac_init */
    unsigned_code(&pb, 0); unsigned_code(&pb, 0);
    put_bits(&pb, 4, 0); /* RPL and wrap */
    signed_code(&pb, 0); /* QP */
    put_bits(&pb, 3, 0); /* QP delta, chroma, deblock */
    if (partitioned) put_bits(&pb, 4, 0); /* PH ownership */
    put_bits(&pb, 3, 0); /* header extensions */
    put_bits(&pb, 1, 1);
    align_put_bits(&pb);
    int bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    GetBitContext g;
    init_get_bits(&g, input, bits);
    int decoded = cbs_h266_read_pps(c, &g, pps);
    init_put_bits(&pb, encoded, sizeof(encoded));
    int wrote = decoded ? decoded : cbs_h266_write_pps(c, &pb, pps);
    int written = put_bits_count(&pb);
    flush_put_bits(&pb);
    if (grid && decoded < 0) {
        printf("repeated: read=%d consumed=%d/%d\n", decoded, get_bits_count(&g), bits);
    } else if (grid) {
        printf("%s: read=%d consumed=%d/%d tile=%d,%d,%d slices=%d write=%d identical=%d\n",
               kind == RECTANGLES ? "rectangles" : "repeated", decoded, get_bits_count(&g), bits,
               pps->slice_top_left_tile_idx[0], pps->slice_top_left_tile_idx[1], pps->slice_top_left_tile_idx[2],
               pps->num_slices_in_subpic[0], wrote, !decoded && !wrote && bits == written && !memcmp(input, encoded, bits / 8));
    } else printf("%s: read=%d consumed=%d/%d rows=%u/%u window=%d,%d,%d,%d write=%d identical=%d\n",
           kind == MANY_ROWS ? "rows" : "window", decoded, get_bits_count(&g), bits, pps->pps_num_exp_tile_rows_minus1,
           pps->num_tile_rows, pps->pps_scaling_win_left_offset, pps->pps_scaling_win_right_offset,
           pps->pps_scaling_win_top_offset, pps->pps_scaling_win_bottom_offset, wrote,
           decoded == 0 && !wrote && bits == written && !memcmp(input, encoded, bits / 8));
    if (kind == RECTANGLES && !decoded) {
        pps->pps_tile_idx_delta_val[0] = 0;
        init_put_bits(&pb, encoded, sizeof(encoded));
        int rejected = cbs_h266_write_pps(c, &pb, pps);
        printf("zero-write: status=%d emitted=%d\n", rejected, put_bits_count(&pb));
    }
    av_buffer_unref(&pps->extension_data.data_ref);
    av_free(pps);
}

int main(int argc, char **argv)
{
    uint8_t header[5];
    CodedBitstreamContext *ctx = NULL;
    if (ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) return 1;
    av_log_set_callback(diagnostic);
    if (argc == 2 && !strcmp(argv[1], "wide")) {
        geometry(ctx, WINDOW); geometry(ctx, MANY_ROWS); ff_cbs_close(&ctx); return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "rectangles")) {
        geometry(ctx, RECTANGLES); geometry(ctx, REPEATED_TILE); ff_cbs_close(&ctx); return 0;
    }
    ctx->trace_read_callback = read_trace;
    ctx->trace_write_callback = write_trace;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned kind = header[0], bytes = AV_RB32(header + 1);
        CodedBitstreamUnit u = { .type = kind, .data_size = bytes };
        if (kind == 255) { ff_cbs_flush(ctx); continue; }
        u.data_ref = av_buffer_allocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!u.data_ref || fread(u.data_ref->data, 1, bytes, stdin) != bytes) return 2;
        u.data = u.data_ref->data;
        ctx->trace_enable = kind == VVC_PPS_NUT;
        if (kind == VVC_PPS_NUT) {
            if (read_pps(ctx, u.data, bytes)) return 3;
        } else {
            printf("provider %u %d\n", kind, ctx->codec->read_unit(ctx, &u));
        }
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    ff_cbs_close(&ctx);
    return ferror(stdin) || ferror(stdout);
}
