/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_ENCODER_CONFIGURE_ADAPTER_H
#define VIVE_DOVI_ENCODER_CONFIGURE_ADAPTER_H
#include <vive_dovi_encoder.h>

typedef struct ViveDVEncoderSetup {
    DOVIContext *s;
    const AVDOVIMetadata *metadata;
    enum AVCodecID codec;
    enum AVDOVICompression compression;
    int compliance, width, height;
    AVRational fps;
    enum AVPixelFormat format;
    enum AVColorSpace matrix;
    enum AVColorPrimaries primaries;
    enum AVColorTransferCharacteristic transfer;
    AVPacketSideData **side_data;
    int *nb_side_data;
    AVDOVIDecoderConfigurationRecord *cfg;
    size_t cfg_size;
} ViveDVEncoderSetup;

static inline ViveDVEncoderSetup *dvecfg_job(uint64_t job)
{
    return (ViveDVEncoderSetup *)(uintptr_t)job;
}

#define DV_SETUP(name, ...)                  \
    bool ff_vive_dvecfg_##name(__VA_ARGS__); \
    bool ff_vive_dvecfg_##name(__VA_ARGS__)

DV_SETUP(settings, uint64_t job, uint64_t *enabled, uint64_t *header,
         uint64_t *compression, uint64_t *compliance)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    *enabled = j->s->enable;
    *header = !!j->metadata;
    *compression = (unsigned)j->compression;
    *compliance = j->compliance;
    return true;
}

DV_SETUP(format, uint64_t job, uint64_t *codec, uint64_t *depth, uint64_t *matrix,
         uint64_t *primaries, uint64_t *transfer)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    switch (j->codec) {
    case AV_CODEC_ID_AV1:  *codec = 1; break;
    case AV_CODEC_ID_H264: *codec = 2; break;
    case AV_CODEC_ID_HEVC: *codec = 3; break;
    default:
        av_unreachable("ff_dovi_configure only used with AV1, H.264 and HEVC");
    }
    *depth = j->format == AV_PIX_FMT_YUV420P ? 8 : j->format == AV_PIX_FMT_YUV420P10 ? 10 : 0;
    *matrix = j->matrix;
    *primaries = j->primaries;
    *transfer = j->transfer;
    return true;
}

DV_SETUP(rate, uint64_t job, uint64_t *width, uint64_t *height, uint64_t *num, uint64_t *den)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    *width = j->width;
    *height = j->height;
    *num = j->fps.num;
    *den = j->fps.den;
    return true;
}

DV_SETUP(guess, uint64_t job, uint64_t *profile)
{
    *profile = ff_dovi_guess_profile_hevc(av_dovi_get_header(dvecfg_job(job)->metadata));
    return true;
}

DV_SETUP(full, uint64_t job, uint64_t *full_range)
{
    *full_range = av_dovi_get_header(dvecfg_job(job)->metadata)->bl_video_full_range_flag;
    return true;
}

DV_SETUP(report, uint64_t job, uint64_t kind, uint64_t a, uint64_t b)
{
    void *logctx = dvecfg_job(job)->s->logctx;
    switch (kind) {
    case 1:
        av_log(logctx, AV_LOG_ERROR, "Coding of Dolby Vision enhancement layers is currently unsupported.");
        break;
    case 2:
        av_log(logctx, AV_LOG_ERROR, "Dolby Vision enabled, but could not determine profile and "
               "compatibility mode. Double-check colorspace and format settings for compatibility?\n");
        break;
    case 3:
        av_log(logctx, AV_LOG_ERROR, "Dolby Vision metadata compression is not permitted for "
               "profiles 7 and earlier. (dv_profile: %d, compression: %d)\n", (int)a, (int)b);
        break;
    case 4:
        av_log(logctx, AV_LOG_ERROR, "Dolby Vision extended metadata compression is experimental "
               "and not supported by devices.");
        break;
    case 5:
        av_log(logctx, AV_LOG_WARNING, "Dolby Vision metadata compression for profile 8 is "
               "known to be unsupported by many devices, use with caution.\n");
        break;
    case 6:
        av_log(logctx, AV_LOG_ERROR, "Coded PPS (%"PRIu64") and width (%d) exceed Dolby "
               "Vision limitations\n", a, (int)b);
        break;
    case 7:
        av_log(logctx, AV_LOG_WARNING, "Coded PPS (%"PRIu64") and width (%d) exceed Dolby "
               "Vision limitations. Ignoring, resulting file may be non-conforming.\n", a, (int)b);
        break;
    }
    return true;
}

DV_SETUP(clear, uint64_t job)
{
    dvecfg_job(job)->s->cfg = (AVDOVIDecoderConfigurationRecord){ 0 };
    return true;
}

DV_SETUP(allocate, uint64_t job, uint64_t *ok)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    j->cfg = av_dovi_alloc(&j->cfg_size);
    *ok = !!j->cfg;
    return true;
}

DV_SETUP(attach, uint64_t job, uint64_t *ok)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    *ok = !!av_packet_side_data_add(j->side_data, j->nb_side_data, AV_PKT_DATA_DOVI_CONF,
                                    j->cfg, j->cfg_size, 0);
    return true;
}

DV_SETUP(free, uint64_t job)
{
    av_free(dvecfg_job(job)->cfg);
    return true;
}

DV_SETUP(publish, uint64_t job, uint64_t major, uint64_t minor, uint64_t profile, uint64_t level,
         uint64_t rpu, uint64_t el, uint64_t bl, uint64_t compatibility, uint64_t compression)
{
    ViveDVEncoderSetup *j = dvecfg_job(job);
    AVDOVIDecoderConfigurationRecord *c = j->cfg;
    c->dv_version_major = major;
    c->dv_version_minor = minor;
    c->dv_profile = profile;
    c->dv_level = level;
    c->rpu_present_flag = rpu;
    c->el_present_flag = el;
    c->bl_present_flag = bl;
    c->dv_bl_signal_compatibility_id = compatibility;
    c->dv_md_compression = compression;
    j->s->cfg = *c;
    return true;
}

#undef DV_SETUP

static av_cold int dvecfg_apply(ViveDVEncoderSetup *job)
{
    uint64_t status;
    if (!vive_dovi_encode_configure((uintptr_t)job, &status))
        return AVERROR_INVALIDDATA;
    switch (status) {
    case 1: return AVERROR(EINVAL);
    case 2: return AVERROR_PATCHWELCOME;
    case 3: return AVERROR(ENOMEM);
    default: return 0;
    }
}

av_cold int ff_dovi_configure_from_codedpar(DOVIContext *s, AVCodecParameters *par,
                                            const AVDOVIMetadata *metadata,
                                            enum AVDOVICompression compression,
                                            int strict_std_compliance)
{
    ViveDVEncoderSetup job = { s, metadata, par->codec_id, compression, strict_std_compliance,
        par->width, par->height, par->framerate, par->format, par->color_space, par->color_primaries,
        par->color_trc, &par->coded_side_data, &par->nb_coded_side_data };
    return dvecfg_apply(&job);
}

av_cold int ff_dovi_configure(DOVIContext *s, AVCodecContext *avctx)
{
    const AVFrameSideData *sd = av_frame_side_data_get(avctx->decoded_side_data,
                                                       avctx->nb_decoded_side_data,
                                                       AV_FRAME_DATA_DOVI_METADATA);
    ViveDVEncoderSetup job = { s, sd ? (const AVDOVIMetadata *)sd->data : NULL, avctx->codec_id,
        AV_DOVI_COMPRESSION_NONE, avctx->strict_std_compliance, avctx->width, avctx->height,
        avctx->framerate, avctx->pix_fmt, avctx->colorspace, avctx->color_primaries, avctx->color_trc,
        &avctx->coded_side_data, &avctx->nb_coded_side_data };
    return dvecfg_apply(&job);
}
#endif
