/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_FLAC_PARSER_LOCAL
#include VIVE_FLAC_PARSER_LOCAL
#else
#include <vive_flac_parser.h>
#endif
#include "libavutil/intreadwrite.h"

typedef struct FlacWindow {
    uint8_t *data;
    size_t start, capacity;
} FlacWindow;

typedef struct FLACParseContext {
    FlacWindow fifo, markers;
    size_t size;
    uint8_t state[176];
} FLACParseContext;

enum {
    FLAC_CONSUMED, FLAC_INPUT, FLAC_FRAME, FLAC_APPEND,
    FLAC_DROP, FLAC_RESERVE_MARKERS, FLAC_REMOVE_PADDING
};

enum { FLAC_RECORD_SIZE = 104, FLAC_INITIAL_BYTES = 13 * 8192 };

static uint8_t *flac_window_data(const FlacWindow *w)
{
    return w->data ? w->data + w->start : NULL;
}

/* Keep the current bytes contiguous. Draining advances a pointer; compact
 * only when a subsequent append needs the space at the front. */
static int flac_window_reserve(FlacWindow *w, size_t used, size_t need,
                               size_t minimum, size_t padding)
{
    size_t capacity = FFMAX(need, minimum);
    if (w->capacity < capacity) {
        if (capacity > SIZE_MAX - padding)
            return AVERROR(ENOMEM);
        uint8_t *data = av_realloc(w->data, capacity + padding);
        if (!data)
            return AVERROR(ENOMEM);
        w->data = data;
        w->capacity = capacity;
    }
    if (need > w->capacity - w->start) {
        memmove(w->data, flac_window_data(w), used);
        w->start = 0;
    }
    return 0;
}

static av_cold int flac_parse_init(AVCodecParserContext *pc)
{
    FLACParseContext *p = pc->priv_data;
    int ret = flac_window_reserve(&p->fifo, 0, 0, FLAC_INITIAL_BYTES, AV_INPUT_BUFFER_PADDING_SIZE);
    if (ret < 0)
        av_log(NULL, AV_LOG_ERROR, "couldn't allocate fifo_buf\n");
    return ret;
}

static av_cold void flac_parse_close(AVCodecParserContext *pc)
{
    FLACParseContext *p = pc->priv_data;
    av_freep(&p->fifo.data);
    av_freep(&p->markers.data);
}

static void flac_parser_log(AVCodecContext *ctx, const uint8_t *reply, size_t offset, size_t size)
{
    uint64_t warnings = AV_RL64(reply + 72);
    if (warnings & 1)
        av_log(ctx, AV_LOG_WARNING, "sample rate change detected in adjacent frames\n");
    if (warnings & 2)
        av_log(ctx, AV_LOG_WARNING, "bits per sample change detected in adjacent frames\n");
    if (warnings & 4)
        av_log(ctx, AV_LOG_WARNING, "blocking strategy change detected in adjacent frames\n");
    if (warnings & 8)
        av_log(ctx, AV_LOG_WARNING, "number of channels change detected in adjacent frames\n");
    if (warnings & 16)
        av_log(ctx, AV_LOG_WARNING, "sample/frame number mismatch in adjacent frames\n");
    if (warnings & 32)
        av_log(ctx, AV_LOG_WARNING,
               "crc check failed from offset %i (frame %"PRId64") to %i (frame %"PRId64")\n",
               (int)offset, (int64_t)AV_RL64(reply + 80),
               (int)(offset + size), (int64_t)AV_RL64(reply + 88));
}

static int flac_parse(AVCodecParserContext *pc, AVCodecContext *ctx,
                      const uint8_t **out, int *out_size, const uint8_t *buf, int size)
{
    static const uint8_t empty[AV_INPUT_BUFFER_PADDING_SIZE];
    FLACParseContext *p = pc->priv_data;
    const int complete = !!(pc->flags & PARSER_FLAG_COMPLETE_FRAMES);
    const int codec_ts = !!(pc->flags & PARSER_FLAG_USE_CODEC_TS);
    const size_t input_view = (size_t)size + (complete ? 17 : 0);
    int begin = 1, failed = 0;
    uint8_t reply[96];

    *out = NULL;
    *out_size = 0;
    for (;;) {
        if (!vive_flac_parser_step(buf ? buf : empty, input_view, p->state, sizeof(p->state),
                flac_window_data(&p->markers), p->markers.capacity - p->markers.start,
                flac_window_data(&p->fifo), p->size, reply, sizeof(reply),
                size, complete, codec_ts, ctx->sample_rate, ctx->ch_layout.nb_channels,
                ctx->ch_layout.order != AV_CHANNEL_ORDER_UNSPEC, begin, failed))
            return size;
        uint64_t action = AV_RL64(reply);
        size_t offset = AV_RL64(reply + 16), amount = AV_RL64(reply + 24);
        begin = failed = 0;
        switch (action) {
        case FLAC_APPEND: {
            size_t required = p->size + amount;
            failed = flac_window_reserve(&p->fifo, p->size, required, AV_RL64(reply + 72),
                                         AV_INPUT_BUFFER_PADDING_SIZE) < 0;
            if (failed) {
                av_log(ctx, AV_LOG_ERROR, "Error buffering data\n");
            } else {
                uint8_t *tail = flac_window_data(&p->fifo) + p->size;
                if (size)
                    memcpy(tail, buf + offset, amount);
                else
                    memset(tail, 0, amount);
                p->size = required;
                memset(tail + amount, 0, AV_INPUT_BUFFER_PADDING_SIZE);
            }
            break;
        }
        case FLAC_DROP: {
            const uint8_t *event = flac_window_data(&p->markers);
            size_t reports = AV_RL64(reply + 72);
            for (size_t i = 0; i < reports; i++, event += 24)
                av_log(ctx, AV_LOG_DEBUG,
                       "dropping low score %i frame header from offset %i to %i\n",
                       (int)AV_RL64(event), (int)AV_RL64(event + 8), (int)AV_RL64(event + 16));
            p->fifo.start += offset;
            p->size -= offset;
            p->markers.start += amount * FLAC_RECORD_SIZE;
            break;
        }
        case FLAC_RESERVE_MARKERS:
            failed = amount > SIZE_MAX / FLAC_RECORD_SIZE ||
                     flac_window_reserve(&p->markers, offset, amount * FLAC_RECORD_SIZE, 0, 0) < 0;
            if (failed)
                av_log(ctx, AV_LOG_ERROR, "couldn't allocate FLACHeaderMarker\n");
            break;
        case FLAC_REMOVE_PADDING:
            p->size -= amount;
            break;
        case FLAC_CONSUMED:
        case FLAC_INPUT:
        case FLAC_FRAME: {
            uint64_t publish = AV_RL64(reply + 64);
            if (publish & 32)
                av_log(ctx, AV_LOG_DEBUG, "Junk frame till offset %i\n", (int)amount);
            if (action == FLAC_FRAME && (publish & 16))
                flac_parser_log(ctx, reply, offset, amount);
            if (publish & 1)
                pc->duration = AV_RL64(reply + 32);
            if (publish & 2)
                ctx->sample_rate = AV_RL64(reply + 40);
            if (publish & 4) {
                av_channel_layout_uninit(&ctx->ch_layout);
                av_channel_layout_from_mask(&ctx->ch_layout, AV_RL64(reply + 48));
            }
            if (publish & 8)
                pc->pts = (int64_t)AV_RL64(reply + 56);
            if (action == FLAC_INPUT) {
                *out = buf;
                *out_size = size;
            } else if (action == FLAC_FRAME) {
                *out = flac_window_data(&p->fifo) + offset;
                *out_size = amount;
            }
            return (int)(int64_t)AV_RL64(reply + 8);
        }
        }
    }
}
