/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct Input {
    int size, position, maximum, final_error;
} Input;

static int read_bytes(void *raw, uint8_t *dst, int count)
{
    Input *s = raw;
    int left = s->size - s->position;
    if (!left) return s->final_error;
    count = FFMIN(count, FFMIN(left, s->maximum));
    for (int i = 0; i < count; i++) dst[i] = (uint8_t)(s->position++ * 37 + 9);
    return count;
}

int main(int argc, char **argv)
{
    assert(argc == 4);
    Input input = {.size=atoi(argv[1]), .maximum=atoi(argv[2]),
                   .final_error=atoi(argv[3]) ? AVERROR(EIO) : AVERROR_EOF};
    AVIOContext *io = avio_alloc_context(av_malloc(127), 127, 0, &input, read_bytes, NULL, NULL);
    AVFormatContext *ctx = avformat_alloc_context();
    AVPacket *packet = av_packet_alloc();
    const AVInputFormat *format = av_find_input_format("g728");
    assert(io && ctx && packet && format);
    ctx->pb = io;
    ctx->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    int rc = avformat_open_input(&ctx, NULL, format, NULL);
    printf("open %d\n", rc);
    if (rc >= 0) {
        AVStream *s = ctx->streams[0];
        AVCodecParameters *p = s->codecpar;
        assert(ctx->nb_streams == 1 && p->codec_id == AV_CODEC_ID_G728 &&
               p->codec_type == AVMEDIA_TYPE_AUDIO && p->ch_layout.u.mask == AV_CH_LAYOUT_MONO);
        printf("stream %d %"PRId64" %d %d %d/%d\n", p->sample_rate, p->bit_rate, p->block_align,
               s->pts_wrap_bits, s->time_base.num, s->time_base.den);
        int at = 0;
        while ((rc = av_read_frame(ctx, packet)) >= 0) {
            printf("packet %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n", packet->size,
                   packet->flags, packet->duration, packet->pos, packet->pts, packet->dts);
            assert(packet->size > 0);
            for (int i = 0; i < packet->size; i++)
                assert(packet->data[i] == (uint8_t)(at++ * 37 + 9));
            av_packet_unref(packet);
        }
        printf("end %d %d\n", rc, at);
        avformat_close_input(&ctx);
    }
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_packet_free(&packet);
    return 0;
}
