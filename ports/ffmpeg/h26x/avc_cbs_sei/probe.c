/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/cbs_h264.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/sei.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_ERROR || level == AV_LOG_TRACE) {
        printf("L%d ", level);
        vprintf(fmt, ap);
    }
}

static void trace(int offset, int width, const char *field, const int *subs, int64_t value)
{
    printf("%d:%d:%s", offset, width, field);
    for (int i = 0; subs && i < subs[0]; ++i)
        printf(":%d", subs[i + 1]);
    printf("=%"PRId64"\n", value);
}

static void trace_read(void *ctx, GetBitContext *gb, int len, const char *name, const int *subs, int64_t value)
{
    trace(get_bits_count(gb), len, name, subs, value);
}

static void trace_write(void *ctx, PutBitContext *pb, int len, const char *name, const int *subs, int64_t value)
{
    trace(put_bits_count(pb), len, name, subs, value);
}

static void install(CodedBitstreamH264Context *c, int id, unsigned flags, unsigned offset)
{
    H264RawSPS *sps = av_refstruct_allocz(sizeof(*sps));
    c->sps[id] = sps;
    sps->seq_parameter_set_id = id;
    sps->bit_depth_luma_minus8 = id == 3 ? 2 : 1;
    sps->bit_depth_chroma_minus8 = id == 3 ? 3 : 2;
    H264RawVUI *v = &sps->vui;
    v->video_full_range_flag = 1;
    v->colour_primaries = 9;
    v->transfer_characteristics = id;
    v->matrix_coefficients = 1;
    v->pic_struct_present_flag = !(flags & 4);
    v->nal_hrd_parameters_present_flag = !!(flags & 1);
    v->vcl_hrd_parameters_present_flag = !!(flags & 2);
    v->nal_hrd_parameters = (H264RawHRD){ .cpb_cnt_minus1 = 1, .initial_cpb_removal_delay_length_minus1 = 4,
        .cpb_removal_delay_length_minus1 = 4, .dpb_output_delay_length_minus1 = 5, .time_offset_length = offset };
    v->vcl_hrd_parameters = (H264RawHRD){ .cpb_cnt_minus1 = 2, .initial_cpb_removal_delay_length_minus1 = 8,
        .cpb_removal_delay_length_minus1 = 7, .dpb_output_delay_length_minus1 = 2, .time_offset_length = offset };
}

static int active(CodedBitstreamContext *ctx)
{
    const H264RawSPS *s = ((CodedBitstreamH264Context *)ctx->priv_data)->active_sps;
    return s ? s->seq_parameter_set_id : -1;
}

static int emit(CodedBitstreamContext *ctx, const SEIMessageTypeDescriptor *d, SEIMessageState state,
                void *object, unsigned size, unsigned start)
{
    uint8_t *out = av_malloc(size + AV_INPUT_BUFFER_PADDING_SIZE);
    memset(out, 0xb5, size + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    init_put_bits(&pb, out, size);
    put_bits(&pb, start, 0);
    int ret = d->write(ctx, &pb, object, &state);
    printf("W%d:%d:%d:%d\n", ret, put_bits_count(&pb), active(ctx), state.extension_present);
    flush_put_bits(&pb);
    fwrite(out, 1, put_bytes_output(&pb), stdout);
    putchar('\n');
    av_free(out);
    return ret;
}

static void invalidate(int type, void *obj)
{
    switch (type) {
    case SEI_TYPE_BUFFERING_PERIOD:
        ((H264RawSEIBufferingPeriod *)obj)->seq_parameter_set_id = 31;
        break;
    case SEI_TYPE_PIC_TIMING:
        ((H264RawSEIPicTiming *)obj)->pic_struct = 9;
        break;
    case SEI_TYPE_PAN_SCAN_RECT:
        ((H264RawSEIPanScanRect *)obj)->pan_scan_rect_id = UINT32_MAX;
        break;
    case SEI_TYPE_RECOVERY_POINT:
        ((H264RawSEIRecoveryPoint *)obj)->changing_slice_group_idc = 3;
        break;
    case SEI_TYPE_FILM_GRAIN_CHARACTERISTICS: {
        H264RawFilmGrainCharacteristics *f = obj;
        f->film_grain_characteristics_cancel_flag = 0;
        if (f->separate_colour_description_present_flag)
            f->film_grain_model_id = 3;
        else
            f->film_grain_bit_depth_luma_minus8 ^= 1;
        break;
    }
    case SEI_TYPE_FRAME_PACKING_ARRANGEMENT: {
        H264RawSEIFramePackingArrangement *f = obj;
        f->frame_packing_arrangement_cancel_flag = 0;
        f->frame_packing_arrangement_type = 10;
        break;
    }
    case SEI_TYPE_DISPLAY_ORIENTATION: {
        H264RawSEIDisplayOrientation *o = obj;
        o->display_orientation_cancel_flag = 0;
        o->display_orientation_repetition_period = 20000;
        break;
    }
    }
}

int main(void)
{
    uint8_t row[9];
    unsigned n = 0;
    CodedBitstreamContext *ctx = NULL;
    if (ff_cbs_init(&ctx, AV_CODEC_ID_H264, NULL) < 0)
        return 1;
    CodedBitstreamH264Context *c = ctx->priv_data;
    ctx->trace_enable = 1;
    ctx->trace_read_callback = trace_read;
    ctx->trace_write_callback = trace_write;
    av_log_set_callback(diagnostic);
    while (fread(row, 1, sizeof(row), stdin) == sizeof(row)) {
        unsigned type = row[0], registry = row[1], hrd = row[2], offset = row[3], start = row[4], flags = row[5];
        unsigned bits = AV_RB24(row + 6), bytes = (bits + 7) / 8;
        const SEIMessageTypeDescriptor *d = ff_cbs_sei_h264_types;
        while (d->type >= 0 && d->type != (int)type)
            d++;
        if (d->type < 0)
            return 2;
        ff_cbs_flush(ctx);
        if (registry) install(c, 3, hrd, offset);
        if (registry >= 2) install(c, 13, hrd, offset);
        if (registry == 3) c->active_sps = c->sps[13];
        uint8_t *src = av_mallocz(bytes + AV_INPUT_BUFFER_PADDING_SIZE);
        void *object = av_mallocz(d->size);
        if (!object || !src || fread(src, 1, bytes, stdin) != bytes)
            return 3;
        GetBitContext gb;
        init_get_bits(&gb, src, bits);
        skip_bits_long(&gb, start);
        SEIMessageState state = { .payload_type = type, .payload_size = bytes, .extension_present = n & 1 };
        printf("record %u, type %u\n", ++n, type);
        int ret = d->read(ctx, &gb, object, &state);
        printf("R%d:%d:%d:%d\n", ret, get_bits_count(&gb), active(ctx), state.extension_present);
        fwrite(object, 1, d->size, stdout);
        putchar('\n');
        if (((flags & 1) && ret < 0) || ((flags & 2) && ret >= 0)) {
            fprintf(stderr, "SEI record %u, type %u, expected flags %u, read %d at %d\n",
                    n, type, flags, ret, get_bits_count(&gb));
            return 4;
        }
        if (ret >= 0 && flags & 1) {
            if (emit(ctx, d, state, object, 2 * bytes + 64, start) < 0)
                return 5;
            if (flags & 4) {
                for (unsigned k = 1; k <= 16; k *= 2)
                    emit(ctx, d, state, object, k, start);
                invalidate(type, object);
                emit(ctx, d, state, object, 2 * bytes + 64, start);
            }
        }
        av_free(object);
        av_free(src);
    }
    ff_cbs_close(&ctx);
    return ferror(stdin) || ferror(stdout);
}
