/* Compile the independent registered-decoder client with the requested libavcodec options. */
#include <stdlib.h>
#include "libavcodec/avcodec.h"

static int vive_video_check_open(AVCodecContext *ctx, const AVCodec *codec, AVDictionary **options)
{
    const char *skip = getenv("VIVE_VIDEO_FILTER"), *conceal = getenv("VIVE_VIDEO_CONCEAL");
    if (skip) ctx->skip_loop_filter = atoi(skip);
    if (conceal) ctx->error_concealment = atoi(conceal);
    const char *threads = getenv("VIVE_VIDEO_THREADS"), *skip_frame = getenv("VIVE_VIDEO_DISCARD");
    const char *crop = getenv("VIVE_VIDEO_IGNORE_CROP"), *tag = getenv("VIVE_VIDEO_TAG");
    if (threads) ctx->thread_count = atoi(threads);
    if (skip_frame) ctx->skip_frame = atoi(skip_frame);
    if (crop && atoi(crop)) ctx->flags2 |= AV_CODEC_FLAG2_IGNORE_CROP;
    if (tag) ctx->codec_tag = (unsigned)strtoul(tag, NULL, 16);
    if (!getenv("VP6_DENY_FRAME") || !atoi(getenv("VP6_DENY_FRAME")))
        ctx->get_buffer2 = avcodec_default_get_buffer2;
    return avcodec_open2(ctx, codec, options);
}
#define avcodec_open2 vive_video_check_open
