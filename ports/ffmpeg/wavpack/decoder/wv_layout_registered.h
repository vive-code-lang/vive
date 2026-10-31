/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wv_layout_exports.h"

typedef struct WvLayoutJob {
    AVCodecContext *av;
    AVFrame *frame;
    AVChannelLayout layout;
} WvLayoutJob;

static WvLayoutJob *wv_layout_job(uint64_t handle) { return (WvLayoutJob *)(uintptr_t)handle; }

bool ff_vive_wv_default_layout(uint64_t handle, uint64_t count)
{
    av_channel_layout_default(&wv_layout_job(handle)->layout, count);
    return true;
}

bool ff_vive_wv_mask_layout(uint64_t handle, uint64_t mask, uint64_t *count)
{
    AVChannelLayout *layout = &wv_layout_job(handle)->layout;
    if (av_channel_layout_from_mask(layout, mask) < 0) return false;
    *count = layout->nb_channels;
    return true;
}

bool ff_vive_wv_clear_layout(uint64_t handle)
{
    av_channel_layout_uninit(&wv_layout_job(handle)->layout);
    return true;
}

bool ff_vive_wv_previous_layout(uint64_t handle, uint64_t *channels, uint64_t *rate, uint64_t *different, uint64_t *had_dsd)
{
    WvLayoutJob *j = wv_layout_job(handle);
    WavpackContext *wc = j->av->priv_data;
    *channels = wc->dsd_channels;
    *rate = j->av->sample_rate;
    *different = av_channel_layout_compare(&j->layout, &j->av->ch_layout) != 0;
    *had_dsd = !!wc->dsdctx;
    return true;
}

bool ff_vive_wv_install_layout(uint64_t handle, uint64_t rate, uint64_t format, uint64_t depth, uint64_t *result)
{
    WvLayoutJob *j = wv_layout_job(handle);
    int ret = av_channel_layout_copy(&j->av->ch_layout, &j->layout);
    *result = ret;
    if (ret < 0) return true;
    j->av->sample_rate = rate;
    j->av->sample_fmt = format;
    j->av->bits_per_raw_sample = depth;
    return true;
}

bool ff_vive_wv_frame_buffer(uint64_t handle, uint64_t samples, uint64_t *result)
{
    WvLayoutJob *j = wv_layout_job(handle);
    j->frame->nb_samples = samples;
    *result = ff_thread_get_buffer(j->av, j->frame, 0);
    return true;
}

bool ff_vive_wv_has_pool(uint64_t context, uint64_t *present, uint64_t *dsd)
{
    *present = !!wv_state(context)->progress_pool;
    *dsd = !!wv_state(context)->dsdctx;
    return true;
}

bool ff_vive_wv_setup_log(uint64_t handle, uint64_t issue)
{
    static const char *const messages[] = { "Custom sample rate missing.\n", "Channel mask does not match the channel count\n", "Error reinitializing the DSD context\n" };
    av_log(wv_layout_job(handle)->av, AV_LOG_ERROR, "%s", messages[issue]);
    return true;
}
