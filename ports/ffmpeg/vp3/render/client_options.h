/* Record public output bands and seed newly allocated grayscale chroma. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/avcodec.h"

static void record_band(AVCodecContext *ctx, const AVFrame *frame, int offset[AV_NUM_DATA_POINTERS],
                        int y, int type, int h)
{
    fprintf(stderr, "BAND y=%d h=%d type=%d offsets=%d,%d,%d,%d,%d,%d,%d,%d\n",
            y, h, type, offset[0], offset[1], offset[2], offset[3], offset[4], offset[5], offset[6], offset[7]);
}

static int readable_planes(AVCodecContext *ctx, AVFrame *frame, int flags)
{
    int rc = avcodec_default_get_buffer2(ctx, frame, flags);
    if (rc < 0) return rc;
    for (int i = 0; i < AV_NUM_DATA_POINTERS && frame->buf[i]; i++)
        memset(frame->buf[i]->data, 0xa5 + i, frame->buf[i]->size);
    return 0;
}

static int configure_vp3(AVCodecContext *ctx, const AVCodec *codec, AVDictionary **options)
{
    const char *threads = getenv("VIVE_VIDEO_THREADS");
    int gray = getenv("VIVE_VP3_GRAY") != NULL;
    if (gray && !CONFIG_GRAY) return AVERROR(ENOSYS);
    const char *tag = getenv("VIVE_VIDEO_TAG");
    if (tag) ctx->codec_tag = strtoul(tag, NULL, 16);
    ctx->thread_count = threads ? atoi(threads) : 1;
    ctx->thread_type = FF_THREAD_FRAME;
    ctx->get_buffer2 = gray ? readable_planes : avcodec_default_get_buffer2;
    if (gray) ctx->flags |= AV_CODEC_FLAG_GRAY;
    if (getenv("VIVE_VP3_BANDS")) ctx->draw_horiz_band = record_band;
    int rc = avcodec_open2(ctx, codec, options);
    if (rc >= 0) fprintf(stderr, "THREADS active=%d workers=%d\n", ctx->active_thread_type, ctx->thread_count);
    return rc;
}
#define avcodec_open2 configure_vp3
