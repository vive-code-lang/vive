/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/mem.h"

typedef struct CountedOutput {
    int64_t position;
    int64_t end;
} CountedOutput;

static int write_count(void *opaque, const uint8_t *data, int size)
{
    CountedOutput *output = opaque;
    output->position += size;
    output->end = FFMAX(output->end, output->position);
    return size;
}

static int64_t seek_count(void *opaque, int64_t offset, int whence)
{
    CountedOutput *output = opaque;
    if (whence == AVSEEK_SIZE)
        return output->end;
    if (whence != SEEK_SET)
        return AVERROR(EINVAL);
    return output->position = offset;
}

int main(void)
{
    AVFormatContext *s = NULL;
    CountedOutput output = { 0 };
    if (avformat_alloc_output_context2(&s, NULL, "argo_cvg", NULL) < 0)
        return 1;
    const FFOutputFormat *mux = ffofmt(s->oformat);
    AVStream *st = avformat_new_stream(s, NULL);
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_ADPCM_PSX;
    st->codecpar->ch_layout = (AVChannelLayout)AV_CHANNEL_LAYOUT_MONO;
    st->codecpar->block_align = 16;
    st->codecpar->sample_rate = 22050;
    AVIOContext *io = avio_alloc_context(av_malloc(4096), 4096, 1, &output, NULL, write_count, seek_count);
    io->direct = 1;
    s->pb = io;
    if (mux->init(s) || mux->write_header(s))
        return 2;
    static uint8_t payload[1 << 20];
    AVPacket packet = { .data = payload, .size = 15 };
    int malformed = mux->write_packet(s, &packet);
    packet.size = sizeof(payload);
    int ret = 0;
    unsigned blocks = 0;
    while (!ret && blocks <= UINT32_MAX / sizeof(payload)) {
        ret = mux->write_packet(s, &packet);
        blocks++;
    }
    avio_flush(io);
    printf("misaligned %d blocks %u wrote %"PRId64" final %d\n", malformed, blocks, output.end, ret);
    s->pb = NULL;
    avformat_free_context(s);
    av_freep(&io->buffer);
    avio_context_free(&io);
    return !(malformed == AVERROR_INVALIDDATA && ret == AVERROR_INVALIDDATA &&
             output.end == (INT64_C(1) << 32) + 12);
}
