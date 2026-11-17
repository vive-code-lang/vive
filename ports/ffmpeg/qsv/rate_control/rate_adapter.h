/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg Quick Sync encoder. Copyright 2013 Yukinori Yamazoe and 2015 Anton Khirnov.
 */
#include <vive_qsv_rate.h>

static int select_rc_mode(AVCodecContext *avctx, QSVEncContext *q)
{
    static const struct { mfxU16 value; const char *name; } modes[] = {
        [0] = { MFX_RATECONTROL_CQP, "constant quantization parameter (CQP)" },
#if QSV_HAVE_VCM
        [1] = { MFX_RATECONTROL_VCM, "video conferencing mode (VCM)" },
#endif
        [2] = { MFX_RATECONTROL_LA, "VBR with lookahead (LA)" },
        [3] = { MFX_RATECONTROL_LA_ICQ, "intelligent constant quality with lookahead (LA_ICQ)" },
        [4] = { MFX_RATECONTROL_ICQ, "intelligent constant quality (ICQ)" },
        [5] = { MFX_RATECONTROL_CBR, "constant bitrate (CBR)" },
#if QSV_HAVE_AVBR
        [6] = { MFX_RATECONTROL_AVBR, "average variable bitrate (AVBR)" },
#endif
        [7] = { MFX_RATECONTROL_QVBR, "constant quality with VBR algorithm (QVBR)" },
        [8] = { MFX_RATECONTROL_VBR, "variable bitrate (VBR)" },
    };
    uint64_t mode, error, quality;
    if (!vive_qsv_rate_control((uint32_t)q->look_ahead, !!(avctx->flags & AV_CODEC_FLAG_QSCALE),
                               (uint32_t)q->vcm, QSV_HAVE_VCM, QSV_HAVE_AVBR,
                               (uint32_t)avctx->global_quality, avctx->bit_rate, avctx->rc_max_rate,
                               avctx->codec_id, AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_AV1,
                               q->avbr_accuracy, q->avbr_convergence,
                               FF_QP2LAMBDA, &mode, &error, &quality))
        return AVERROR(EINVAL);
    if (error == 1) {
        av_log(avctx, AV_LOG_ERROR,
               "VCM ratecontrol mode requested, but is not supported by this SDK version\n");
        return AVERROR(ENOSYS);
    }
    if (error == 2) {
        av_log(avctx, AV_LOG_ERROR,
               "More than one of: { constant qscale, lookahead, VCM } requested, "
               "only one of them can be used at a time.\n");
        return AVERROR(EINVAL);
    }
    if (error == 3) {
        av_log(avctx, AV_LOG_ERROR, "Using the %s ratecontrol method without "
               "setting bitrate. Please use the b option to set the desired bitrate.\n", modes[mode].name);
        return AVERROR(EINVAL);
    }
    if (quality) {
        avctx->global_quality = quality;
        av_log(avctx, AV_LOG_WARNING, "Using the constant quantization "
               "parameter (CQP) by default. Please use the global_quality "
               "option and other options for a quality-based mode or the b "
               "option and other options for a bitrate-based mode if the "
               "default is not the desired choice.\n");
    }
    q->param.mfx.RateControlMethod = modes[mode].value;
    av_log(avctx, AV_LOG_VERBOSE, "Using the %s ratecontrol method\n", modes[mode].name);
    return 0;
}
