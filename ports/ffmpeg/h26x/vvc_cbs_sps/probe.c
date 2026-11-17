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

static void extension(const H266RawExtensionData *e)
{
    printf("extension %zu %d\n", e->bit_length, !!e->data_ref);
    if (e->data) fwrite(e->data, 1, (e->bit_length + 7) / 8, stdout);
}
/* Log compiled syntax state without serializing process-specific pointers.
 * The field list omits the separately tested bodies of nested syntax calls. */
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

static void raw(const H266RawSPS *p)
{
    /* Serialize observed values, so local C offsets and field widths can
     * differ across controls without concealing a changed value. */
#define DUMP_H266RawVPS(rank, name, t, member, label)
#define DUMP_H266RawSPS(rank, name, t, member, label) do { \
    static const FFViveCBSMember desc = FFV_CBS_MEMBER##rank(t, member, label); \
    values((const uint8_t *)p, &desc, sizeof(p->member)); \
} while (0);
#define VSQ_MEMBER0(name,t,m,l) DUMP_##t(0,name,t,m,l)
#define VSQ_MEMBER1(name,t,m,l) DUMP_##t(1,name,t,m,l)
#define VSQ_MEMBER2(name,t,m,l) DUMP_##t(2,name,t,m,l)
#include "vvc_sps_members.inc"
#undef VSQ_MEMBER0
#undef VSQ_MEMBER1
#undef VSQ_MEMBER2
#undef DUMP_H266RawSPS
#undef DUMP_H266RawVPS
    extension(&p->extension_data);
    extension(&p->vui.extension_data);
}

static void write_sps(CodedBitstreamContext *c, H266RawSPS *p, size_t room)
{
    uint8_t *bytes = av_mallocz(room + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    init_put_bits(&pb, bytes, room);
    int ret = cbs_h266_write_sps(c, &pb, p);
    int bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    printf("write %zu %d %d\n", room, ret, bits);
    fwrite(bytes, 1, (bits + 7) / 8, stdout);
    av_free(bytes);
}

static int read_sps(CodedBitstreamContext *c, const uint8_t *data, int bytes)
{
    int full = bytes * 8;
    H266RawSPS *p = av_mallocz(sizeof(*p));
    if (!p) return 1;
    const CodedBitstreamH266Context *priv = c->priv_data;
    for (int limit = 0; limit <= full; ) {
        GetBitContext g;
        init_get_bits(&g, data, limit);
        int status = cbs_h266_read_sps(c, &g, p);
        printf("read %d %d %d\n", limit, status, get_bits_count(&g));
        raw(p);
        if (priv->vps[0])
            printf("VPS 0: %d %d %d\n", priv->vps[0]->vps_max_layers_minus1,
                   priv->vps[0]->vps_independent_layer_flag[0], priv->vps[0]->vps_layer_id[0]);
        else
            puts("VPS 0 absent");
        if (limit == full && !status) {
            int capacities[] = {0, 1, 2, 5, bytes / 2, bytes + 16};
            for (int j = 0; j < FF_ARRAY_ELEMS(capacities); j++)
                write_sps(c, p, capacities[j]);
            p->sps_max_sublayers_minus1 = 7;
            write_sps(c, p, bytes + 16);
        }
        av_buffer_unref(&p->extension_data.data_ref);
        av_buffer_unref(&p->vui.extension_data.data_ref);
        if (limit == full) break;
        memset(p, 0, sizeof(*p));
        limit = FFMIN(full, limit + (limit < 36 ? 1 : FFMAX(1, full / 19)));
    }
    av_free(p);
    return 0;
}

static int default_vps(CodedBitstreamContext *ctx)
{
    H266RawSPS *sps = av_mallocz(sizeof(*sps));
    if (!sps) return 1;
    uint8_t bytes[4 + AV_INPUT_BUFFER_PADDING_SIZE] = {0x03, (VVC_SPS_NUT << 3) | 1, 0x40, 0};
    for (int refuse = 1; refuse >= 0; refuse--) {
        GetBitContext gb;
        init_get_bits(&gb, bytes, 24);
        if (refuse) av_max_alloc(1);
        int status = cbs_h266_read_sps(ctx, &gb, sps);
        av_max_alloc(INT_MAX);
        CodedBitstreamH266Context *priv = ctx->priv_data;
        printf("default VPS %d: status=%d at=%d present=%d layer=%d\n", refuse, status,
               get_bits_count(&gb), !!priv->vps[0], priv->vps[0] ? priv->vps[0]->vps_layer_id[0] : -1);
        if (status != (refuse ? AVERROR(ENOMEM) : AVERROR_INVALIDDATA) ||
            get_bits_count(&gb) != 24 || (refuse ? priv->vps[0] != NULL :
            !priv->vps[0] || priv->vps[0]->vps_layer_id[0] != 3)) return 2;
    }
    av_free(sps);
    return 0;
}
int main(int argc, char **argv)
{
    uint8_t header[5];
    CodedBitstreamContext *ctx = NULL;
    if (ff_cbs_init(&ctx, AV_CODEC_ID_VVC, NULL) < 0) return 1;
    av_log_set_callback(diagnostic);
    if (default_vps(ctx)) return 3;
    ff_cbs_flush(ctx);
    ctx->trace_read_callback = read_trace;
    ctx->trace_write_callback = write_trace;
    while (fread(header, 1, sizeof(header), stdin) == sizeof(header)) {
        unsigned kind = header[0], bytes = AV_RB32(header + 1);
        CodedBitstreamUnit u = { .type = kind, .data_size = bytes };
        if (kind == 255) { ff_cbs_flush(ctx); continue; }
        u.data_ref = av_buffer_allocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!u.data_ref || fread(u.data_ref->data, 1, bytes, stdin) != bytes) return 2;
        u.data = u.data_ref->data;
        ctx->trace_enable = kind == VVC_SPS_NUT;
        if (kind == VVC_SPS_NUT) {
            if (read_sps(ctx, u.data, bytes)) return 3;
        } else {
            printf("provider %u %d\n", kind, ctx->codec->read_unit(ctx, &u));
        }
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    ff_cbs_close(&ctx);
    return ferror(stdin) || ferror(stdout);
}
