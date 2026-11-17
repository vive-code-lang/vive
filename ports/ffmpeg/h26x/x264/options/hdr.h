/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "x264_options_api.h"

#if CONFIG_LIBX264_HDR10
typedef struct X264Mastering {
    x264_param_t *params;
    const AVMasteringDisplayMetadata *metadata;
} X264Mastering;

bool ff_vive_xo_enable_mastering(uint64_t handle)
{
    X264Mastering *job = (X264Mastering *)(uintptr_t)handle;
    job->params->mastering_display.b_mastering_display = 1;
    return true;
}

bool ff_vive_xo_mastering_value(uint64_t handle, uint64_t field, uint64_t scale)
{
    X264Mastering *job = (X264Mastering *)(uintptr_t)handle;
    const AVMasteringDisplayMetadata *m = job->metadata;
    const AVRational *source[] = {
        &m->display_primaries[0][0], &m->display_primaries[0][1], &m->display_primaries[1][0],
        &m->display_primaries[1][1], &m->display_primaries[2][0], &m->display_primaries[2][1],
        &m->white_point[0], &m->white_point[1]
    };
    int *dest[] = {
        &job->params->mastering_display.i_red_x, &job->params->mastering_display.i_red_y,
        &job->params->mastering_display.i_green_x, &job->params->mastering_display.i_green_y,
        &job->params->mastering_display.i_blue_x, &job->params->mastering_display.i_blue_y,
        &job->params->mastering_display.i_white_x, &job->params->mastering_display.i_white_y
    };
    *dest[field] = av_rescale_q(1, *source[field], (AVRational){ 1, scale });
    return true;
}

bool ff_vive_xo_mastering_luminance(uint64_t handle, uint64_t field, uint64_t scale)
{
    X264Mastering *job = (X264Mastering *)(uintptr_t)handle;
    const AVMasteringDisplayMetadata *m = job->metadata;
    const AVRational *source[] = { &m->max_luminance, &m->min_luminance };
    int64_t *dest[] = { &job->params->mastering_display.i_display_max, &job->params->mastering_display.i_display_min };
    *dest[field] = av_rescale_q(1, *source[field], (AVRational){ 1, scale });
    return true;
}

static void handle_mdcv(x264_param_t *params, const AVMasteringDisplayMetadata *metadata)
{
    X264Mastering job = {params, metadata};
    av_assert0(vive_x264_mastering_display((uintptr_t)&job, metadata->has_primaries, metadata->has_luminance));
}

typedef struct X264HDR {
    x264_param_t *params;
    const AVFrameSideData *light, *mastering;
} X264HDR;

bool ff_vive_xo_light(uint64_t handle)
{
    X264HDR *job = (X264HDR *)(uintptr_t)handle;
    const AVContentLightMetadata *m = (const AVContentLightMetadata *)job->light->data;
    job->params->content_light_level.i_max_cll = m->MaxCLL;
    job->params->content_light_level.i_max_fall = m->MaxFALL;
    job->params->content_light_level.b_cll = 1;
    return true;
}

bool ff_vive_xo_mastering(uint64_t handle)
{
    X264HDR *job = (X264HDR *)(uintptr_t)handle;
    handle_mdcv(job->params, (const AVMasteringDisplayMetadata *)job->mastering->data);
    return true;
}
#endif

static void handle_side_data(AVCodecContext *avctx, x264_param_t *params)
{
#if CONFIG_LIBX264_HDR10
    X264HDR job = {
        params,
        av_frame_side_data_get(avctx->decoded_side_data, avctx->nb_decoded_side_data, AV_FRAME_DATA_CONTENT_LIGHT_LEVEL),
        av_frame_side_data_get(avctx->decoded_side_data, avctx->nb_decoded_side_data, AV_FRAME_DATA_MASTERING_DISPLAY_METADATA),
    };
    av_assert0(vive_x264_initial_side_data((uintptr_t)&job, job.light != NULL, job.mastering != NULL));
#endif
}
