/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "volume.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vmd_context(uint64_t key)
{
    return (AVFilterContext *)(uintptr_t)key;
}

bool vmd_visit_plane(uint64_t key, uint64_t raw, uint64_t plane, uint64_t length, uint64_t big)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    VolDetectContext *vd = vmd_context(key)->priv;
    return vive_volumedetect_row(frame->extended_data[plane], length,
                                 (uint8_t *)vd->histogram, sizeof(vd->histogram), big);
}

bool vmd_forward(uint64_t key, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vmd_context(key)->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

bool vmd_release(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vmd_log10(uint64_t bits, uint64_t *result)
{
    *result = av_double2int(log10(av_int2double(bits)));
    return true;
}

bool vmd_samples(uint64_t key, uint64_t total)
{
    av_log(vmd_context(key), AV_LOG_INFO, "n_samples: %"PRId64"\n", (int64_t)total);
    return true;
}

bool vmd_volume(uint64_t key, uint64_t peak, uint64_t bits)
{
    av_log(vmd_context(key), AV_LOG_INFO, "%s_volume: %.1f dB\n", peak ? "max" : "mean",
           av_int2double(bits));
    return true;
}

bool vmd_bin(uint64_t key, uint64_t index, uint64_t count)
{
    av_log(vmd_context(key), AV_LOG_INFO, "histogram_%udb: %"PRId64"\n", (unsigned)index, (int64_t)count);
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *frame)
{
    uint64_t status;
    if (!vive_volumedetect_frame((uintptr_t)inlink->dst, (uintptr_t)frame, frame->nb_samples,
                                 frame->ch_layout.nb_channels, av_sample_fmt_is_planar(frame->format),
                                 HAVE_BIGENDIAN, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    VolDetectContext *vd = ctx->priv;
    uint64_t bins[92];
    vive_volumedetect_report((uintptr_t)ctx, (const uint8_t *)vd->histogram,
                             sizeof(vd->histogram), (uint8_t *)bins, sizeof(bins), HAVE_BIGENDIAN);
}
