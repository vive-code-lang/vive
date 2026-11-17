/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/dovi_rpu.h"
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "vive_dovi_encoder.h"

typedef struct Trace {
    char events[1024];
    size_t used;
    int fault;
    void *allocated;
} Trace;
static Trace *trace;

static void note(char event) { trace->events[trace->used++] = event; }
static void log_line(void *opaque, int level, const char *fmt, va_list args)
{
    note(level == AV_LOG_WARNING ? 'W' : 'E');
    trace->used += vsnprintf(trace->events + trace->used, sizeof(trace->events) - trace->used, fmt, args);
}
static AVDOVIDecoderConfigurationRecord *allocate(size_t *size)
{
    note('A');
    return trace->allocated = trace->fault == 1 ? NULL : av_dovi_alloc(size);
}
static AVPacketSideData *attach(AVPacketSideData **sd, int *count, enum AVPacketSideDataType type,
                                void *data, size_t size, int flags)
{
    av_assert0(data == trace->allocated);
    note('T');
    return trace->fault == 2 ? NULL : av_packet_side_data_add(sd, count, type, data, size, flags);
}
static void release(void *p)
{
    av_assert0(p == trace->allocated);
    note('F');
    av_free(p);
}

#define av_dovi_alloc allocate
#define av_packet_side_data_add attach
#define av_free release
#define ff_dovi_configure stock_configure
#define ff_dovi_configure_from_codedpar stock_codedpar
#include "stock_configure.inc"
#undef ff_dovi_configure
#undef ff_dovi_configure_from_codedpar
#include "vive_dovi_encoder_configure_adapter.h"
#undef av_free
#undef av_packet_side_data_add
#undef av_dovi_alloc

/* Compare each level's PPS and width independently, including equal thresholds. */
static unsigned check_levels(void)
{
    unsigned checked = 0;
    for (int a = 1; a < FF_ARRAY_ELEMS(dv_levels); a++)
        for (int b = 1; b < FF_ARRAY_ELEMS(dv_levels); b++)
            for (int dw = -1; dw <= 1; dw++)
                for (int dp = -1; dp <= 1; dp++) {
                    int w = dv_levels[a].width + dw, expected = 0;
                    uint64_t pps = dv_levels[b].pps + dp, level;
                    for (int l = 1; l < FF_ARRAY_ELEMS(dv_levels); l++)
                        if (w <= dv_levels[l].width && pps <= dv_levels[l].pps) {
                            expected = l; break;
                        }
                    av_assert0(vive_dovi_encode_level(pps, w, &level) && level == expected);
                    checked++;
                }
    return checked;
}

static uint32_t seed = 0x764f0519;
static unsigned sample(unsigned n)
{
    seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
    return seed % n;
}

typedef struct Observation {
    DOVIContext s;
    Trace trace;
    AVPacketSideData *data;
    int count, status;
} Observation;

int main(void)
{
    const enum AVCodecID codecs[] = { AV_CODEC_ID_HEVC, AV_CODEC_ID_H264, AV_CODEC_ID_AV1 };
    const enum AVPixelFormat formats[] = { AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV444P10 };
    const int modes[] = { FF_DOVI_AUTOMATIC, 0, 1 };
    const int tags[][3] = {
        { AVCOL_SPC_UNSPECIFIED, AVCOL_PRI_UNSPECIFIED, AVCOL_TRC_UNSPECIFIED },
        { AVCOL_SPC_IPT_C2, AVCOL_PRI_BT709, AVCOL_TRC_BT709 },
        { AVCOL_SPC_BT2020_NCL, AVCOL_PRI_BT2020, AVCOL_TRC_SMPTE2084 },
        { AVCOL_SPC_BT2020_NCL, AVCOL_PRI_BT2020, AVCOL_TRC_ARIB_STD_B67 },
        { AVCOL_SPC_BT709, AVCOL_PRI_BT709, AVCOL_TRC_BT709 },
        { AVCOL_SPC_BT709, AVCOL_PRI_BT2020, AVCOL_TRC_SMPTE2084 },
    };
    const AVRational rates[] = { {0,0}, {24000,1001}, {24,1}, {60,1}, {120,1}, {240,1} };
    const unsigned trials = 64000;
    unsigned ok = 0, refused = 0, layers = 0, oom = 0, emitted = 0;
    AVDOVIMetadata *meta = av_dovi_metadata_alloc(NULL);
    AVDOVIRpuDataHeader *hdr = av_dovi_get_header(meta);
    av_log_set_callback(log_line);
    for (unsigned i = 0; i < trials; i++) {
        Observation o[2] = { 0 };
        int encoder = i & 1, enable = modes[sample(3)], compression = sample(6);
        int compliance = (int)sample(7) - 3, kind = sample(7), fault = sample(9);
        int has_meta = sample(3) != 0, previous = sample(3), c = sample(6);
        AVCodecParameters par = { .codec_id = codecs[sample(3)], .format = formats[sample(3)],
            .width = sample(2) ? 1920 : dv_levels[1 + sample(13)].width + (int)sample(3) - 1,
            .height = sample(2) ? 1080 : sample(8200), .framerate = rates[sample(6)],
            .color_space = tags[c][0], .color_primaries = tags[c][1], .color_trc = tags[c][2] };
        AVCodecContext avctx = { .codec_id = par.codec_id, .strict_std_compliance = compliance,
            .width = par.width, .height = par.height, .pix_fmt = par.format, .framerate = par.framerate,
            .colorspace = par.color_space, .color_primaries = par.color_primaries, .color_trc = par.color_trc };
        AVFrameSideData frame_sd = { .type = AV_FRAME_DATA_DOVI_METADATA, .data = (uint8_t *)meta };
        AVFrameSideData *input[] = {&frame_sd};
        avctx.decoded_side_data = input;
        avctx.nb_decoded_side_data = has_meta;
        *hdr = (AVDOVIRpuDataHeader){ .vdr_rpu_profile = kind <= 1 ? 0 : kind < 6 ? 1 : 2,
            .bl_video_full_range_flag = kind == 1 || kind == 3,
            .el_spatial_resampling_filter_flag = kind >= 4, .disable_residual_flag = 0,
            .vdr_bit_depth = kind == 5 ? 12 : 10 };
        for (int v = 0; v < 2; v++) {
            Observation *x = &o[v];
            trace = &x->trace;
            trace->fault = fault;
            x->s.enable = enable;
            memset(&x->s.cfg, 0xab, sizeof(x->s.cfg));
            if (previous) {
                AVPacketSideData *sd = av_packet_side_data_new(&x->data, &x->count,
                    previous == 1 ? AV_PKT_DATA_DOVI_CONF : AV_PKT_DATA_STRINGS_METADATA, 4, 0);
                memcpy(sd->data, "keep", 4);
            }
            if (encoder) {
                avctx.coded_side_data = x->data; avctx.nb_coded_side_data = x->count;
                x->status = (v ? ff_dovi_configure : stock_configure)(&x->s, &avctx);
                x->data = avctx.coded_side_data; x->count = avctx.nb_coded_side_data;
            } else {
                par.coded_side_data = x->data; par.nb_coded_side_data = x->count;
                x->status = (v ? ff_dovi_configure_from_codedpar : stock_codedpar)(
                    &x->s, &par, has_meta ? meta : NULL, compression, compliance);
                x->data = par.coded_side_data; x->count = par.nb_coded_side_data;
            }
        }
        av_assert0(o[0].status == o[1].status && o[0].count == o[1].count &&
                   !memcmp(&o[0].s.cfg, &o[1].s.cfg, sizeof(o[0].s.cfg)) &&
                   o[0].trace.used == o[1].trace.used &&
                   !memcmp(o[0].trace.events, o[1].trace.events, o[0].trace.used));
        for (int j = 0; j < o[0].count; j++)
            av_assert0(o[0].data[j].type == o[1].data[j].type && o[0].data[j].size == o[1].data[j].size &&
                       !memcmp(o[0].data[j].data, o[1].data[j].data, o[0].data[j].size));
        ok += !o[1].status;
        emitted += !o[1].status && o[1].s.cfg.dv_version_major == 1;
        refused += o[1].status == AVERROR(EINVAL);
        layers += o[1].status == AVERROR_PATCHWELCOME;
        oom += o[1].status == AVERROR(ENOMEM);
        for (int v = 0; v < 2; v++)
            av_packet_side_data_free(&o[v].data, &o[v].count);
    }
    av_free(meta);
    printf("levels=%u public_calls=%u ok=%u published=%u invalid=%u unsupported=%u enomem=%u\n",
           check_levels(), trials, ok, emitted, refused, layers, oom);
    return 0;
}
