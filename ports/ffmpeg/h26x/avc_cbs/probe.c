/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_h264.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static int refuse_slice_ref, refused;

static void diagnostic(void *unused, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(format, args);
    }
}

static void trace(void *ctx, GetBitContext *gb, int len, const char *name, const int *subs, int64_t value)
{
    printf("field %d %d %s %"PRId64"\n", get_bits_count(gb), len, name, value);
    if (refuse_slice_ref && !refused) {
        /* Unit allocation precedes the first field. Refuse the later retain. */
        av_max_alloc(1);
        refused = 1;
    }
}

static void write_trace(void *ctx, PutBitContext *pb, int len, const char *name, const int *subs, int64_t value)
{
    printf("emit %d %d %s %"PRId64"\n", put_bits_count(pb), len, name, value);
}

static void state(CodedBitstreamContext *ctx)
{
    CodedBitstreamH264Context *h = ctx->priv_data;
    int total_sps = 0, total_pps = 0;
    for (int i = 0; i < FF_ARRAY_ELEMS(h->sps); i++)
        total_sps += !!h->sps[i];
    for (int i = 0; i < FF_ARRAY_ELEMS(h->pps); i++)
        total_pps += !!h->pps[i];
    printf("sets %d:%d %d:%d %u\n", total_sps, h->active_sps ? h->active_sps->seq_parameter_set_id : -1,
           total_pps, h->active_pps ? h->active_pps->pic_parameter_set_id : -1, h->last_slice_nal_unit_type);
}

static void write_unit(CodedBitstreamContext *ctx, CodedBitstreamUnit *u, uint8_t *bytes, int capacity)
{
    PutBitContext pb;
    init_put_bits(&pb, bytes, capacity);
    const int status = ctx->codec->write_unit(ctx, u, &pb);
    const int bits = put_bits_count(&pb);
    flush_put_bits(&pb);
    printf("write %d %d\n", status, bits);
    fwrite(bytes, 1, (bits + 7) / 8, stdout);
    putchar('\n');
}

static int read_units(CodedBitstreamContext *ctx)
{
    uint8_t header[6];
    while (fread(header, 1, 6, stdin) == 6) {
        const int mode = header[0];
        const unsigned size = AV_RB32(header + 2);
        CodedBitstreamUnit u = { .type = header[1], .data_size = size };
        u.data_ref = av_buffer_allocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!u.data_ref || fread(u.data_ref->data, 1, size, stdin) != size)
            return 1;
        u.data = u.data_ref->data;
        const int slice = u.type == H264_NAL_SLICE || u.type == H264_NAL_IDR_SLICE ||
                          u.type == H264_NAL_AUXILIARY_SLICE;
        if (mode == 1) {
            ff_cbs_flush(ctx);
        } else if (mode == 4) {
            uint8_t scratch[16];
            write_unit(ctx, &u, scratch, sizeof(scratch));
        } else {
            int status;
            refuse_slice_ref = mode == 3 && slice;
            refused = 0;
            if (mode == 5)
                av_max_alloc(1);
            status = ctx->codec->read_unit(ctx, &u);
            av_max_alloc(INT_MAX);
            printf("read %u %d %d %d\n", u.type, status, !!u.content_ref, av_buffer_get_ref_count(u.data_ref));
            if (slice && u.content) {
                H264RawSlice *s = u.content;
                printf("slice %td %zu %d %d\n", s->data ? s->data - u.data : -1, s->data_size,
                       s->data_bit_start, s->data_ref && s->data_ref->buffer == u.data_ref->buffer);
            }
            if (status >= 0) {
                uint8_t *out = av_mallocz(size + 4096);
                if (mode == 2 && slice)
                    ((H264RawSlice *)u.content)->data = NULL;
                write_unit(ctx, &u, out, mode == 6 ? 1 : size + 4096);
                av_free(out);
            }
        }
        state(ctx);
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    return ferror(stdin) || ferror(stdout);
}

static void discard(CodedBitstreamContext *ctx)
{
    H264RawSlice slice = {0};
    for (unsigned kind = 0; kind < 36; kind++)
        for (int skip = -17; skip <= 50; skip++)
            for (unsigned type = 0; type < 11; type++)
                for (unsigned ref = 0; ref <= 2; ref++) {
                    CodedBitstreamUnit u = { .type = kind, .content = ref == 2 ? NULL : &slice };
                    slice.header.nal_unit_header.nal_ref_idc = ref;
                    slice.header.slice_type = type;
                    putchar('0' + ctx->codec->discarded_unit(ctx, &u, (enum AVDiscard)skip));
                }
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *ctx = NULL;
    av_log_set_callback(diagnostic);
    if (ff_cbs_init(&ctx, AV_CODEC_ID_H264, NULL) < 0)
        return 1;
    ctx->trace_enable = 1;
    ctx->trace_read_callback = trace;
    ctx->trace_write_callback = write_trace;
    if (argc > 1)
        discard(ctx);
    else if (read_units(ctx))
        return 1;
    ff_cbs_close(&ctx);
    return ferror(stdout);
}
