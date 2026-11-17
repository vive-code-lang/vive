/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFViveX265Formats {
    const AVCodecContext *av;
    const AVCodec *codec;
    enum AVCodecConfig config;
    unsigned flags;
    const void **out;
    int *count;
} FFViveX265Formats;

bool ff_vive_x265_default_config(uint64_t handle, uint64_t *status)
{
    FFViveX265Formats *job = (FFViveX265Formats *)(uintptr_t)handle;
    *status = (int64_t)ff_default_get_supported_config(job->av, job->codec, job->config,
                                                      job->flags, job->out, job->count);
    return true;
}
bool ff_vive_x265_depth(uint64_t depth, uint64_t *present)
{
    *present = x265_api_get(depth) != NULL;
    return true;
}
bool ff_vive_x265_publish_formats(uint64_t handle, uint64_t depth)
{
    FFViveX265Formats *job = (FFViveX265Formats *)(uintptr_t)handle;
    static const struct { const enum AVPixelFormat *p; int count; } ranges[] = {
        { x265_csp_eight, FF_ARRAY_ELEMS(x265_csp_eight) - 1 },
        { x265_csp_ten, FF_ARRAY_ELEMS(x265_csp_ten) - 1 },
        { x265_csp_twelve, FF_ARRAY_ELEMS(x265_csp_twelve) - 1 },
    };
    const unsigned index = (depth - 8) >> 1;
    *job->out = ranges[index].p;
    *job->count = ranges[index].count;
    return true;
}
static int libx265_get_supported_config(const AVCodecContext *av, const AVCodec *codec,
                                        enum AVCodecConfig config, unsigned flags,
                                        const void **out, int *count)
{
    FFViveX265Formats job = { av, codec, config, flags, out, count };
    uint64_t status;
    av_assert0(vive_x265_formats((uintptr_t)&job, config == AV_CODEC_CONFIG_PIX_FORMAT,
                                (int64_t)AVERROR_EXTERNAL, &status));
    return (int)status;
}
