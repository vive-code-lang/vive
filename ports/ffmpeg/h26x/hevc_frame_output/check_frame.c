/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/decode.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/h2645_sei.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/h274.h"
#include "libavcodec/aom_film_grain.h"
#include "libavcodec/dovi_rpu.h"
#include "libavutil/md5.h"
#include "libavutil/film_grain_params.h"

static int fault, suppress_clocks;
static AVFilmGrainParams grain;

static int trace_common(AVFrame *frame, H2645SEI *sei, enum AVCodecID codec, AVCodecContext *ctx,
                  const H2645VUI *vui, unsigned depth, unsigned chroma, int seed)
{
    printf(" common(%d,%d,%u,%u,%d)", sei->mastering_display.present,
           sei->content_light.present, depth, chroma, seed);
    return fault == 1 ? -71 : 0;
}
static int trace_clocks(const AVCodecContext *ctx, AVFrame *f, enum AVFrameSideDataType type,
                  size_t size, AVFrameSideData **side)
{
    printf(" clocks(%zu)", size);
    *side = NULL;
    if (fault == 2)
        return -72;
    if (!suppress_clocks)
        *side = av_frame_new_side_data(f, type, size);
    return 0;
}
static AVBufferRef *trace_reference(const AVBufferRef *buf)
{
    printf(" ref");
    return fault == 3 ? NULL : av_buffer_ref(buf);
}
static int trace_plus(const AVCodecContext *ctx, AVFrame *f, enum AVFrameSideDataType t, AVBufferRef **buf)
{
    printf(" plus");
    int ret = fault == 4 ? -74 : 0;
    if (!ret && !av_frame_side_data_add(&f->side_data, &f->nb_side_data, t, buf, 0))
        ret = AVERROR(ENOMEM);
    av_buffer_unref(buf);
    return ret;
}
static AVFrameSideData *trace_rpu(AVFrame *f, enum AVFrameSideDataType t, AVBufferRef *buf)
{
    printf(" rpu");
    return fault == 5 ? NULL : av_frame_new_side_data_from_buf(f, t, buf);
}
static AVFrameSideData *trace_vivid(AVFrameSideData ***sd, int *n, enum AVFrameSideDataType t,
                              AVBufferRef **buf, unsigned flags)
{
    printf(" vivid(%u)", flags);
    return fault == 7 ? NULL : av_frame_side_data_add(sd, n, t, buf, flags);
}
static int trace_attach_dovi(DOVIContext *ctx, AVFrame *f)
{
    printf(" dovi");
    return fault == 6 ? -76 : 0;
}
static const AVFilmGrainParams *trace_select_grain(const AVFrame *frame)
{
    printf(" grain%d", grain.type);
    return &grain;
}
static int grain_call(char which, AVFrame *out, const AVFrame *in, const AVFilmGrainParams *params)
{
    printf(" %c%d", which, params == &grain);
    return 0;
}
static int hardware_end(AVCodecContext *ctx)
{
    printf(" hw");
    return fault ? -81 : 0;
}

#define ff_h2645_sei_to_frame trace_common
#define ff_frame_new_side_data trace_clocks
#define av_buffer_ref trace_reference
#define ff_frame_new_side_data_from_buf trace_plus
#define av_frame_new_side_data_from_buf trace_rpu
#define av_frame_side_data_add trace_vivid
#define ff_dovi_attach_side_data trace_attach_dovi
#define av_film_grain_params_select trace_select_grain
#define ff_h274_apply_film_grain(out, in, params) grain_call('h', out, in, params)
#define ff_aom_apply_film_grain(out, in, params) grain_call('a', out, in, params)
#include "libavcodec/hevc/hevcdec.c"
#undef av_buffer_ref

static HEVCContext decoder;
static HEVCFrame picture;
static HEVCSPS sps;
static HEVCPPS pps;
static AVCodecContext codec;
static const FFHWAccel hw = { .end_frame = hardware_end };

static void metadata_case(unsigned mask, unsigned nal, unsigned clocks_count)
{
    HEVCContext *s = &decoder;
    AVBufferRef *hdr = av_buffer_alloc(1), *dolby = av_buffer_alloc(1), *hivid = av_buffer_alloc(1);
    hdr->data[0] = 19; dolby->data[0] = 37; hivid->data[0] = 91;
    picture.f = av_frame_alloc();
    s->nal_unit_type = nal;
    s->no_rasl_output_flag = (mask >> 4) & 1;
    s->sei.common.mastering_display.present = (int)(mask % 4) - 1;
    s->sei.common.content_light.present = 2;
    s->sei.timecode.present = mask & 1;
    s->sei.timecode.num_clock_ts = clocks_count;
    for (unsigned i = 0; i < clocks_count; ++i) {
        s->sei.timecode.cnt_dropped_flag[i] = i & 1;
        s->sei.timecode.hours_value[i] = 1 + i;
        s->sei.timecode.minutes_value[i] = 17;
        s->sei.timecode.seconds_value[i] = 21;
        s->sei.timecode.n_frames[i] = 3 + i;
    }
    if (mask & 2) s->sei.common.dynamic_hdr_plus.info = av_buffer_ref(hdr);
    if (mask & 4) s->rpu_buf = av_buffer_ref(dolby);
    if (mask & 8) s->sei.common.dynamic_hdr_vivid.info = av_buffer_ref(hivid);
    printf("meta %u/%u/%u/%d/%d", mask, nal, clocks_count, fault, suppress_clocks);
    int result = set_side_data(s);
    AVDictionaryEntry *tag = av_dict_get(picture.f->metadata, "timecode", NULL, 0);
    printf(" => %d counts=%d,%d clocks=%d tag=%s rpu=%d refs=%d,%d,%d",
           result, s->sei.common.mastering_display.present, s->sei.common.content_light.present,
           s->sei.timecode.num_clock_ts, tag ? tag->value : ".", !!s->rpu_buf,
           av_buffer_get_ref_count(hdr), av_buffer_get_ref_count(dolby), av_buffer_get_ref_count(hivid));
    for (int i = 0; i < picture.f->nb_side_data; ++i) {
        const AVFrameSideData *sd = picture.f->side_data[i];
        printf(" sd(%d,%zu)", sd->type, sd->size);
        if (sd->type == AV_FRAME_DATA_S12M_TIMECODE) {
            const uint32_t *t = (const uint32_t *)sd->data;
            for (unsigned j = 0; j <= t[0]; ++j) printf(" %08x", t[j]);
        } else printf(" %u", sd->data[0]);
    }
    av_frame_free(&picture.f);
    av_buffer_unref(&s->sei.common.dynamic_hdr_plus.info);
    av_buffer_unref(&s->sei.common.dynamic_hdr_vivid.info);
    av_buffer_unref(&s->rpu_buf);
    printf(" remaining=%d,%d,%d\n", av_buffer_get_ref_count(hdr),
           av_buffer_get_ref_count(dolby), av_buffer_get_ref_count(hivid));
    av_buffer_unref(&hdr); av_buffer_unref(&dolby); av_buffer_unref(&hivid);
}

int main(void)
{
    HEVCContext *s = &decoder;
    av_log_set_level(AV_LOG_QUIET);
    s->avctx = &codec; codec.framerate = (AVRational){ 30000, 1001 };
    s->cur_frame = &picture; picture.pps = &pps; picture.poc = 19;
    pps.sps = &sps; sps.bit_depth = 10; sps.bit_depth_chroma = 12;
    const unsigned nals[] = { 1, 16, 19, 23, 32 };
    for (unsigned i = 0; i < 512; ++i) {
        fault = (i / 32) % 8; suppress_clocks = i >> 8;
        metadata_case(i & 31, nals[i % FF_ARRAY_ELEMS(nals)], i % 4);
    }
    picture.f = av_frame_alloc(); picture.frame_grain = av_frame_alloc();
    picture.frame_grain->buf[0] = av_buffer_allocz(1);
    picture.f->format = AV_PIX_FMT_GRAY8;
    picture.f->width = codec.coded_width = picture.f->height = codec.coded_height = 1;
    if (av_frame_get_buffer(picture.f, 32) < 0) return 1;
    picture.f->data[0][0] = 43;
    s->md5_ctx = av_md5_alloc();
    s->layers[0].cur_frame = &picture;
    for (unsigned i = 0; i < 192; ++i) {
        fault = i & 1;
        codec.hwaccel = (i & 2) ? &hw.p : NULL;
        codec.err_recognition = ((i & 4) ? AV_EF_CRCCHECK : 0) | ((i & 8) ? AV_EF_EXPLODE : 0);
        s->sei.picture_hash.is_md5 = !!(i & 16);
        av_md5_sum(s->sei.picture_hash.md5[0], picture.f->data[0], 1);
        s->sei.picture_hash.md5[0][0] ^= !!(i & 32);
        picture.needs_fg = i / 64 != 0;
        grain.type = i / 64;
        printf("end %u", i);
        int ret = hevc_frame_end(s, &s->layers[0]);
        printf(" => %d check=%d\n", ret, s->sei.picture_hash.is_md5);
    }
    av_freep(&s->md5_ctx);
    av_freep(&s->checksum_buf);
    av_frame_free(&picture.f); av_frame_free(&picture.frame_grain);
    return 0;
}
