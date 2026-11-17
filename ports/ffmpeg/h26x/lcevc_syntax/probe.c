/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_lcevc.h"
#include "libavutil/intreadwrite.h"

static void log_message(void *p, int level, const char *fmt, va_list va)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, va);
    }
}

static void field(const char *mode, int pos, int n, const char *name, const int *subs, int64_t value)
{
    printf("%s %d %d %s", mode, pos, n, name);
    if (subs)
        for (int i = 1; i <= *subs; ++i)
            printf(" %d", subs[i]);
    printf(" = %"PRId64"\n", value);
}
static void read_trace(void *unused, GetBitContext *gb, int n, const char *name, const int *subs, int64_t value)
{ field("r", get_bits_count(gb), n, name, subs, value); }
static void write_trace(void *unused, PutBitContext *pb, int n, const char *name, const int *subs, int64_t value)
{ field("w", put_bits_count(pb), n, name, subs, value); }

static int fragments(void)
{
    CodedBitstreamContext *ctx = NULL;
    if (ff_cbs_init(&ctx, AV_CODEC_ID_LCEVC, NULL) < 0)
        return 1;
    ctx->trace_enable = 1;
    ctx->trace_read_callback = read_trace;
    ctx->trace_write_callback = write_trace;
    CodedBitstreamFragment frag = {0};
    uint8_t head[5];
    while (fread(head, 1, 5, stdin) == 5) {
        unsigned size = AV_RB32(head + 1);
        uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!data || fread(data, 1, size, stdin) != size)
            return 1;
        int got = ff_cbs_read(ctx, &frag, NULL, data, size);
        printf("nals %d %d %d\n", got, frag.nb_units, ctx->trace_enable);
        if (got >= 0) {
            if (head[0] && frag.nb_units && frag.units[0].content) {
                LCEVCRawNAL *nal = frag.units[0].content;
                nal->nal_unit_header.nal_unit_type = 31;
            }
            int err = ff_cbs_write_fragment_data(ctx, &frag);
            printf("written %d %zu %d\n", err, frag.data_size, ctx->trace_enable);
            if (err >= 0)
                fwrite(frag.data, 1, frag.data_size, stdout);
        }
        ff_cbs_fragment_reset(&frag);
        av_free(data);
    }
    ff_cbs_fragment_free(&frag);
    ff_cbs_close(&ctx);
    return ferror(stdin) || ferror(stdout);
}

int main(int argc, char **argv)
{
    uint8_t row[8];
    av_log_set_callback(log_message);
    if (argc == 2 && !strcmp(argv[1], "nal")) return fragments();
    while (fread(row, 1, sizeof(row), stdin) == sizeof(row)) {
        int type = row[0], flags = row[1], bits = AV_RB16(row + 2);
        int capacity = AV_RB16(row + 4), size = AV_RB16(row + 6);
        uint8_t *input = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        uint8_t *out = av_mallocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!input || !out || fread(input, 1, size, stdin) != size)
            return 1;
        CodedBitstreamContext *ctx = NULL;
        if (ff_cbs_init(&ctx, AV_CODEC_ID_LCEVC, NULL) < 0)
            return 1;
        ctx->trace_enable = 1;
        ctx->trace_read_callback = read_trace;
        ctx->trace_write_callback = write_trace;
        CodedBitstreamLCEVCContext *priv = ctx->priv_data;
        if (flags & 1) {
            priv->gc = av_refstruct_allocz(sizeof(*priv->gc));
            priv->gc->planes_type = !!(flags & 2);
            priv->gc->transform_type = !!(flags & 4);
            priv->gc->temporal_enabled_flag = !!(flags & 8);
        }
        if (flags & 16) {
            priv->pc = av_refstruct_allocz(sizeof(*priv->pc));
            priv->pc->no_enhancement_bit_flag = !!(flags & 32);
            priv->pc->temporal_signalling_present_flag = !!(flags & 64);
        }
        priv->dithering_control_flag = !!(flags & 4);
        const LCEVCProcessBlockTypeDescriptor *d = ff_cbs_lcevc_process_block_find_type(ctx, type);
        LCEVCRawProcessBlock b = { .payload_type = type, .payload_size = size };
        if (!d || ff_cbs_lcevc_alloc_process_block_payload(&b, d) < 0)
            return 1;
        LCEVCProcessBlockState state = { .payload_type = type, .payload_size = size };
        GetBitContext gb;
        if (init_get_bits(&gb, input, bits) < 0)
            return 1;
        printf("case %d %d %d %d %d\n", type, flags, bits, capacity, size);
        int r = d->read(ctx, &gb, b.payload, &state, 28 + !!(flags & 16));
        printf("read %d %d %d\n", r, get_bits_count(&gb), priv->dithering_control_flag);
        if (r >= 0) {
            if (type == 3) {
                LCEVCRawEncodedData *data = b.payload;
                data->data = input + data->header_size;
            }
            if (flags & 128) {
                if (type == 1) ((LCEVCRawGlobalConfig *)b.payload)->planes_type ^= 1;
                if (type == 2) ((LCEVCRawPictureConfig *)b.payload)->level1_filtering_enabled_flag ^= 1;
                if (type == 5) ((LCEVCRawAdditionalInfo *)b.payload)->vui.overscan_appropriate_flag ^= 1;
            }
            PutBitContext pb;
            init_put_bits(&pb, out, capacity);
            int w = d->write(ctx, &pb, b.payload, &state, 28 + !!(flags & 16));
            int count = put_bits_count(&pb);
            printf("write %d %d %d\n", w, count, priv->dithering_control_flag);
            flush_put_bits(&pb);
            fwrite(out, 1, (count + 7) / 8, stdout);
        }
        av_refstruct_unref(&b.payload_ref);
        ff_cbs_close(&ctx);
        av_free(input);
        av_free(out);
    }
    return ferror(stdin) || ferror(stdout);
}
