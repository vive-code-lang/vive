/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vpcc_pixel.h"

typedef struct {
    void *logctx;
    const AVCodecParameters *par;
    const uint8_t *data;
    int size;
    GetBitContext header;
} ViveVPCCSource;

bool ff_vive_vpcc_begin(uint64_t job, uint64_t *status)
{
    ViveVPCCSource *s = (ViveVPCCSource *)(uintptr_t)job;
    *status = init_get_bits8(&s->header, s->data, s->size);
    return true;
}

bool ff_vive_vpcc_bits(uint64_t job, uint64_t width, uint64_t *value)
{
    ViveVPCCSource *s = (ViveVPCCSource *)(uintptr_t)job;
    *value = get_bits_long(&s->header, width);
    return true;
}

bool ff_vive_vpcc_report(uint64_t job, uint64_t reason)
{
    ViveVPCCSource *s = (ViveVPCCSource *)(uintptr_t)job;
    if (s->logctx) {
        if (reason)
            av_log(s->logctx, AV_LOG_WARNING, "VP9 profile and/or bit depth not set or could not be derived\n");
        else
            av_log(s->logctx, AV_LOG_ERROR, "Unsupported pixel format (%d)\n", s->par->format);
    }
    return true;
}

int ff_isom_get_vpcc_features(void *logctx, const AVCodecParameters *par, const uint8_t *data, int len,
                              const AVRational *frame_rate, VPCC *vpcc)
{
    ViveVPCCSource s = {.logctx = logctx, .par = par, .data = data, .size = len};
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(par->format);
    int chroma = vpcc_subsampling(par->format, par->chroma_location);
    uint64_t profile, level, depth, status;
    bool ok = vive_vpcc_features((uintptr_t)&s, par->profile, par->level, par->width, par->height,
                                 frame_rate ? frame_rate->num : 0, frame_rate ? frame_rate->den : 0,
                                 AV_PROFILE_UNKNOWN, AV_LEVEL_UNKNOWN, desc ? desc->comp[0].depth : -1,
                                 chroma, len, AVERROR_INVALIDDATA, &profile, &level, &depth, &status);
    if (!ok) return AVERROR_BUG;
    if ((int64_t)status < 0) return (int)status;
    *vpcc = (VPCC){.profile = profile, .level = level, .bitdepth = depth, .chroma_subsampling = chroma,
                   .full_range_flag = par->color_range == AVCOL_RANGE_JPEG};
    return 0;
}

int ff_isom_write_vpcc(void *logctx, AVIOContext *pb, const uint8_t *data, int len, const AVCodecParameters *par)
{
    uint8_t record[12];
    VPCC v;
    int ret = ff_isom_get_vpcc_features(logctx, par, data, len, NULL, &v);
    if (ret < 0) return ret;
    vive_vpcc_record(v.profile, v.level, v.bitdepth, v.chroma_subsampling, v.full_range_flag, par->color_primaries,
                     par->color_trc, par->color_space, record, sizeof(record));
    avio_write(pb, record, sizeof(record));
    return 0;
}
