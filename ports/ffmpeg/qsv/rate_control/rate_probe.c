/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/qsvenc.h"
#include "libavutil/bprint.h"
#include "libavutil/pixdesc.h"

#if QSV_PROBE_CHECKED
#define RATE_SOURCE <rate_adapter.h>
#else
#define RATE_SOURCE "qsv-rate-native.inc"
#endif

/* FFmpeg makes AVBR and VCM available together in Windows SDK builds. */
#if QSV_HAVE_AVBR && QSV_HAVE_VCM
#define NATIVE_QSV_EXTRA_MODES 1
#else
#define NATIVE_QSV_EXTRA_MODES 0
#endif
#undef QSV_HAVE_VCM
#undef QSV_HAVE_AVBR
#define QSV_HAVE_VCM 0
#define QSV_HAVE_AVBR 0
#define select_rc_mode select_base_sdk
#include RATE_SOURCE
#undef select_rc_mode
#undef QSV_HAVE_VCM
#undef QSV_HAVE_AVBR
#define QSV_HAVE_VCM 1
#define QSV_HAVE_AVBR 1
#define select_rc_mode select_full_sdk
#include RATE_SOURCE
#undef select_rc_mode

static AVBPrint logs;
static void capture(void *ptr, int level, const char *fmt, va_list args)
{
    unsigned pos = logs.len;
    av_bprintf(&logs, "%d/", level);
    av_vbprintf(&logs, fmt, args);
    for (; pos < logs.len; pos++)
        if (logs.str[pos] == '\n') logs.str[pos] = '|';
}

static void observe(int full, enum AVCodecID codec, int la, int qscale, int vcm,
                    int quality, int64_t rate, int64_t maxrate, int accuracy, int convergence)
{
    AVCodecContext ctx = {0};
    QSVEncContext q = {0};
    ctx.codec_id = codec;
    ctx.flags = qscale ? AV_CODEC_FLAG_QSCALE : 0;
    ctx.global_quality = quality;
    ctx.bit_rate = rate;
    ctx.rc_max_rate = maxrate;
    q.look_ahead = la;
    q.vcm = vcm;
    q.avbr_accuracy = accuracy;
    q.avbr_convergence = convergence;
    q.param.mfx.RateControlMethod = 0xcafe;
    av_bprint_clear(&logs);
    int status = full ? select_full_sdk(&ctx, &q) : select_base_sdk(&ctx, &q);
    printf("%d %d %d %d %d %d %lld %lld %d %d => %d %d %u %s\n", full, codec, la, qscale, vcm,
           quality, (long long)rate, (long long)maxrate, accuracy, convergence,
           status, ctx.global_quality, q.param.mfx.RateControlMethod, logs.str);
}

#if CONFIG_QSVENC
#undef QSV_HAVE_AVBR
#undef QSV_HAVE_VCM
#define QSV_HAVE_AVBR NATIVE_QSV_EXTRA_MODES
#define QSV_HAVE_VCM NATIVE_QSV_EXTRA_MODES
#if NATIVE_QSV_EXTRA_MODES
#define select_rc_mode select_full_sdk
#else
#define select_rc_mode select_base_sdk
#endif

/* Accept the option set at the SDK's Query boundary. The initializer above
 * that call is the original FFmpeg code, with the real pixel/codec mappings. */
static unsigned queries;
static int check_enc_param(AVCodecContext *ctx, QSVEncContext *q)
{
    queries++;
    return 1;
}
#include "qsv-gop-native.inc"
#include "qsv-init-native.inc"

static void init_case(enum AVCodecID codec, unsigned scenario)
{
    AVCodecContext ctx = {0};
    QSVEncContext q = {0};
    ctx.codec_id = codec;
    ctx.width = 128;
    ctx.height = 72;
    ctx.pix_fmt = AV_PIX_FMT_NV12;
    ctx.time_base = (AVRational){1, 25};
    ctx.framerate = (AVRational){25, 1};
    ctx.gop_size = 24;
    ctx.compression_level = FF_COMPRESSION_DEFAULT;
    ctx.qmin = ctx.qmax = -1;
    q.ver.Major = 2;
    q.ver.Minor = 9;
    switch (scenario) {
    case 1: ctx.global_quality = 24 * FF_QP2LAMBDA; break;
    case 2: ctx.bit_rate = ctx.rc_max_rate = 1800000; break;
    case 3: ctx.bit_rate = 1000000; ctx.rc_max_rate = 1800000; ctx.global_quality = 3000; break;
    case 4: q.look_ahead = 1; ctx.bit_rate = 1000000; break;
    case 5: q.look_ahead = 1; ctx.flags |= AV_CODEC_FLAG_QSCALE; break;
    case 6: q.vcm = 1; break;
    case 7: q.look_ahead = 1; break;
    }
    queries = 0;
    av_bprint_clear(&logs);
    int ret = init_video_param(&ctx, &q);
    printf("init %d %u => %d %u %d %u %u %u %u %s\n", codec, scenario, ret, queries,
           ctx.global_quality, q.param.mfx.RateControlMethod, q.param.mfx.TargetKbps,
           q.param.mfx.MaxKbps, q.param.mfx.BRCParamMultiplier, logs.str);
}
#endif

int main(void)
{
    const enum AVCodecID codecs[] = {
        AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_MPEG2VIDEO, AV_CODEC_ID_VP9, AV_CODEC_ID_AV1
    };
    const int qualities[] = {-1, 0, 3000};
    const int64_t rates[] = {0, 1000, INT64_C(1) << 35};
    av_bprint_init(&logs, 0, AV_BPRINT_SIZE_UNLIMITED);
    av_log_set_callback(capture);
    av_log_set_level(AV_LOG_TRACE);
    for (int full = 0; full < 2; full++) {
        for (size_t c = 0; c < FF_ARRAY_ELEMS(codecs); c++)
            for (size_t q = 0; q < FF_ARRAY_ELEMS(qualities); q++)
                for (size_t r = 0; r < FF_ARRAY_ELEMS(rates); r++)
                    for (size_t m = 0; m < FF_ARRAY_ELEMS(rates); m++)
                        for (int flags = 0; flags < 4; flags++)
                            observe(full, codecs[c], 0, 0, 0, qualities[q], rates[r], rates[m],
                                    flags & 1, flags & 2);
        for (int la = -1; la < 2; la++)
            for (int fixed = 0; fixed < 2; fixed++)
                for (int vcm = 0; vcm < 2; vcm++)
                    for (int q = 0; q < 2; q++)
                        for (int r = 0; r < 2; r++)
                            observe(full, AV_CODEC_ID_HEVC, la, fixed, vcm, q, r, 0, 1, 1);
    }
#if CONFIG_QSVENC
    for (size_t c = 0; c < FF_ARRAY_ELEMS(codecs); c++)
        for (unsigned scenario = 0; scenario < 8; scenario++)
            init_case(codecs[c], scenario);
#endif
    av_bprint_finalize(&logs, NULL);
    return 0;
}
