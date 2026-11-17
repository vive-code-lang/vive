/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct {
    int size, seed, step, share, refuse, flags, stream;
    int64_t pts, dts, duration, pos;
    int flush;
} Input;

/* FFmpeg's text and level are observable. The default context pointer prefix
 * depends on the process address space, so use the public logging callback. */
static void logger(void *ctx, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_VERBOSE) {
        printf("log[%d] ", level);
        vprintf(format, args);
    }
}

static uint8_t octet(const Input *in, int index)
{
    return in->seed + (uint32_t)index * in->step;
}

static void released(void *opaque, uint8_t *data)
{
    int *count = opaque;
    assert(++*count == 1);
    av_free(data);
}

static void flush_context(AVBSFContext *bsf)
{
    int releases = 0;
    AVPacket *pending = av_packet_alloc();
    AVPacket *next = av_packet_alloc();
    AVPacket *out = av_packet_alloc();
    uint8_t *data = av_mallocz(1 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(pending && next && out && data && !av_new_packet(next, 1));
    pending->buf = av_buffer_create(data, 1 + AV_INPUT_BUFFER_PADDING_SIZE, released, &releases, 0);
    assert(pending->buf);
    pending->data = data;
    pending->size = 1;
    assert(!av_bsf_send_packet(bsf, pending));
    assert(av_bsf_send_packet(bsf, next) == AVERROR(EAGAIN) && next->size == 1 && next->buf);
    av_bsf_flush(bsf);
    assert(releases == 1 && av_bsf_receive_packet(bsf, out) == AVERROR(EAGAIN));
    assert(!av_bsf_send_packet(bsf, NULL) && av_bsf_receive_packet(bsf, out) == AVERROR_EOF);
    av_bsf_flush(bsf);
    assert(av_bsf_receive_packet(bsf, out) == AVERROR(EAGAIN));
    av_packet_free(&pending);
    av_packet_free(&next);
    av_packet_free(&out);
}

static void exercise(AVBSFContext *bsf, FILE *bodies, int id, const Input *in)
{
    if (in->flush)
        flush_context(bsf);
    int releases = 0;
    size_t offset = 3 + (id % 5);
    size_t allocation = offset + in->size + AV_INPUT_BUFFER_PADDING_SIZE;
    uint8_t *base = av_mallocz(allocation);
    AVPacket *p = av_packet_alloc();
    assert(p && base);
    p->buf = av_buffer_create(base, allocation, released, &releases,
                              in->share == 2 ? AV_BUFFER_FLAG_READONLY : 0);
    assert(p->buf);
    AVBuffer *original = p->buf->buffer;
    p->data = base + offset;
    p->size = in->size;
    for (int i = 0; i < p->size; i++)
        p->data[i] = octet(in, i);
    AVBufferRef *held = in->share == 1 ? av_buffer_ref(p->buf) : NULL;
    assert(in->share != 1 || held);

    p->pts = in->pts; p->dts = in->dts; p->duration = in->duration;
    p->pos = in->pos; p->flags = in->flags; p->stream_index = in->stream;
    p->time_base = (AVRational){3, 17};
    p->opaque = &releases;
    p->opaque_ref = av_buffer_alloc(1);
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(p->opaque_ref && side);
    p->opaque_ref->data[0] = id + 6;
    side[0] = 91; side[1] = id; side[2] = 0;
    assert(!av_bsf_send_packet(bsf, p) && !p->buf && !p->data && !p->opaque_ref);
    if (in->refuse)
        av_max_alloc(1);
    int ret = av_bsf_receive_packet(bsf, p);
    av_max_alloc(SIZE_MAX);
    printf("receive %d %d\n", id, ret);
    if (!ret) {
        assert(p->size == in->size && p->pts == in->pts && p->dts == in->dts);
        assert(p->duration == in->duration && p->pos == in->pos && p->flags == in->flags);
        assert(p->stream_index == in->stream && p->time_base.num == 3 && p->time_base.den == 17);
        assert(p->opaque == &releases && p->opaque_ref && p->opaque_ref->data[0] == id + 6);
        size_t size;
        const uint8_t *tag = av_packet_get_side_data(p, AV_PKT_DATA_STRINGS_METADATA, &size);
        assert(p->side_data_elems == 1 && tag && size == 3 && tag[0] == 91 && tag[1] == id && !tag[2]);
        printf("output %d %d %td %d\n", id, !releases && p->buf->buffer == original,
               p->data - p->buf->data, av_buffer_get_ref_count(p->buf));
        assert(fwrite(p->data, 1, p->size, bodies) == (size_t)p->size);
    } else {
        assert(!p->buf && !p->data && !p->size && !p->opaque_ref && !p->side_data_elems);
    }
    if (held) {
        for (int i = 0; i < in->size; i++)
            assert(held->data[offset + i] == octet(in, i));
        av_buffer_unref(&held);
    }
    av_packet_unref(p);
    assert(releases == 1 && av_bsf_receive_packet(bsf, p) == AVERROR(EAGAIN));
    av_packet_free(&p);
}

int main(int argc, char **argv)
{
    /* FILTER AMOUNT DROP LEGACY WRAPPED TB_NUM TB_DEN PAYLOADS */
    assert(argc == 9);
    setvbuf(stdout, NULL, _IOLBF, 0);
    av_log_set_level(AV_LOG_VERBOSE);
    av_log_set_callback(logger);
    const AVBitStreamFilter *filter = av_bsf_get_by_name(argv[1]);
    AVBSFContext *ctx;
    assert(filter && !av_bsf_alloc(filter, &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    ctx->par_in->codec_id = atoi(argv[5]) ? AV_CODEC_ID_WRAPPED_AVFRAME : AV_CODEC_ID_MPEG2VIDEO;
    ctx->time_base_in = (AVRational){atoi(argv[6]), atoi(argv[7])};
    if (strcmp(argv[2], "-")) assert(!av_opt_set(ctx->priv_data, "amount", argv[2], 0));
    if (strcmp(argv[3], "-")) assert(!av_opt_set(ctx->priv_data, "drop", argv[3], 0));
    if (atoi(argv[4])) assert(!av_opt_set_int(ctx->priv_data, "dropamount", atoi(argv[4]), 0));
    FILE *bodies = fopen(argv[8], "wb");
    assert(bodies);
    int ret = av_bsf_init(ctx);
    printf("init %d\n", ret);
    printf("errors %d %d %d %d\n", AVERROR(EAGAIN), AVERROR(ENOMEM), AVERROR(EINVAL), AVERROR_PATCHWELCOME);
    if (!ret) {
        Input in;
        int id = 0, fields;
        while ((fields = scanf("%d%d%d%d%d%"SCNd64"%"SCNd64"%"SCNd64"%"SCNd64"%d%d%d",
                               &in.size, &in.seed, &in.step, &in.share, &in.refuse, &in.pts, &in.dts,
                               &in.duration, &in.pos, &in.flags, &in.stream, &in.flush)) != EOF) {
            assert(fields == 12);
            exercise(ctx, bodies, id++, &in);
        }
        AVPacket *tail = av_packet_alloc();
        assert(tail && !av_bsf_send_packet(ctx, NULL));
        assert(av_bsf_receive_packet(ctx, tail) == AVERROR_EOF);
        av_packet_free(&tail);
    }
    fclose(bodies);
    av_bsf_free(&ctx);
    return 0;
}
