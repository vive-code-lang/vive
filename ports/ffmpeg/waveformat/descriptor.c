/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/riff.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint8_t data[131072];
    int size, at, chunk, fail;
} Pipe;

static int input(void *opaque, uint8_t *data, int size)
{
    Pipe *pipe = opaque;
    int take = FFMIN(size, FFMIN(pipe->chunk, pipe->size - pipe->at));
    if (pipe->fail >= 0) {
        if (pipe->at >= pipe->fail)
            take = AVERROR(EIO);
        else
            take = FFMIN(pipe->fail - pipe->at, take);
    }
    if (!take)
        take = AVERROR_EOF;
    printf("read %d %d %d\n", pipe->at, size, take);
    if (take > 0) {
        memcpy(data, pipe->data + pipe->at, take);
        pipe->at += take;
    }
    return take;
}

static int output(void *opaque, const uint8_t *data, int size)
{
    Pipe *pipe = opaque;
    int take = size;
    if (pipe->fail >= 0) {
        if (pipe->at >= pipe->fail)
            take = AVERROR(EIO);
        else
            take = FFMIN(pipe->fail - pipe->at, take);
    }
    printf("write %d %d %d\n", pipe->at, size, take);
    if (take > 0) {
        assert(pipe->at + take <= sizeof(pipe->data));
        memcpy(pipe->data + pipe->at, data, take);
        pipe->at += take;
    }
    return take;
}

static void hex(const uint8_t *data, int size)
{
    for (int i = 0; i < size; i++)
        printf("%02x", data[i]);
    putchar('\n');
}

static void io_free(AVIOContext **pb)
{
    av_freep(&(*pb)->buffer);
    avio_context_free(pb);
}

static uint64_t number(const char *s)
{
    return strtoull(s, NULL, 0);
}

static void read_descriptor(AVFormatContext *s, AVCodecParameters *p, char **arg)
{
    Pipe pipe = { .chunk = atoi(arg[4]), .fail = atoi(arg[5]) };
    FILE *f = fopen(arg[0], "rb");
    int capacity = atoi(arg[3]), ret;
    assert(f);
    pipe.size = fread(pipe.data, 1, sizeof(pipe.data), f);
    fclose(f);
    AVIOContext *pb = avio_alloc_context(av_malloc(capacity), capacity, 0, &pipe, input, NULL, NULL);
    assert(pb);
    p->sample_rate = 1234;
    p->bits_per_coded_sample = 7;
    p->block_align = 9;
    p->codec_id = AV_CODEC_ID_PCM_U8;
    av_channel_layout_default(&p->ch_layout, 2);
    p->extradata = av_mallocz(4 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(p->extradata);
    memcpy(p->extradata, "warm", 4);
    p->extradata_size = 4;
    if (atoi(arg[6]))
        av_max_alloc(1);
    ret = ff_get_wav_header(s, pb, p, atoi(arg[1]), atoi(arg[2]));
    av_max_alloc(SIZE_MAX);
    printf("result %d tell %" PRId64 " error %d codec %s tag %u rate %d bits %d block %d bitrate %" PRId64
           " channels %d order %d mask %" PRIx64 "\n", ret, avio_tell(pb), pb->error,
           avcodec_get_name(p->codec_id), p->codec_tag, p->sample_rate, p->bits_per_coded_sample,
           p->block_align, p->bit_rate, p->ch_layout.nb_channels, p->ch_layout.order,
           p->ch_layout.order == AV_CHANNEL_ORDER_NATIVE ? p->ch_layout.u.mask : 0);
    io_free(&pb);
    AVCodecParameters *copy = avcodec_parameters_alloc();
    assert(copy && avcodec_parameters_copy(copy, p) == 0);
    printf("owned extradata %d ", copy->extradata_size);
    hex(copy->extradata, copy->extradata_size);
    assert(copy->extradata_size == p->extradata_size);
    avcodec_parameters_free(&copy);
}

static void write_descriptor(AVFormatContext *s, AVCodecParameters *p, char **arg)
{
    const AVCodecDescriptor *desc = avcodec_descriptor_get_by_name(arg[0]);
    int n = atoi(arg[10]), cap = atoi(arg[13]);
    Pipe pipe = { .fail = atoi(arg[14]) };
    AVIOContext *pb = avio_alloc_context(av_malloc(cap), cap, 1, &pipe, NULL, output, NULL);
    assert(pb && desc && n >= 0);
    pb->direct = atoi(arg[15]);
    p->codec_type = AVMEDIA_TYPE_AUDIO;
    p->codec_id = desc->id;
    p->codec_tag = number(arg[1]);
    p->sample_rate = atoi(arg[2]);
    p->bit_rate = number(arg[3]);
    p->ch_layout.nb_channels = atoi(arg[4]);
    if (number(arg[5]))
        assert(!av_channel_layout_from_mask(&p->ch_layout, number(arg[5])));
    p->bits_per_coded_sample = atoi(arg[6]);
    p->block_align = atoi(arg[7]);
    p->frame_size = atoi(arg[8]);
    p->bits_per_raw_sample = atoi(arg[9]);
    if (n) {
        p->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        assert(p->extradata);
        for (int i = 0; i < n; i++)
            p->extradata[i] = 17 + i * 13;
        p->extradata_size = n;
    }
    s->strict_std_compliance = atoi(arg[12]);
    int ret = ff_put_wav_header(s, pb, p, number(arg[11]));
    avio_flush(pb);
    printf("result %d tell %" PRId64 " error %d bytes %d ", ret, avio_tell(pb), pb->error, pipe.at);
    hex(pipe.data, pipe.at);
    io_free(&pb);
}

int main(int argc, char **argv)
{
    AVFormatContext *s = avformat_alloc_context();
    AVCodecParameters *p = avcodec_parameters_alloc();
    assert(s && p && argc >= 2);
    if (!strcmp(argv[1], "codecs")) {
        static const int depths[] = {1, 8, 16, 24, 32, 64};
        static const int edges[] = {INT32_MIN, -8, -1, 0, 7, 9, 15, 17, 31, 33, 55, 63, 65, INT32_MAX};
        static const unsigned tags[] = {0, 1, 3, 17, 0x45, 0xfffe, 0xffff, 0x10000, UINT32_MAX};
        for (unsigned tag = 0; tag <= UINT16_MAX; ++tag)
            for (size_t j = 0; j < sizeof(depths) / sizeof(*depths); ++j) {
                uint32_t value = ff_wav_codec_get_id(tag, depths[j]);
                fwrite(&value, sizeof(value), 1, stdout);
            }
        for (size_t i = 0; i < sizeof(tags) / sizeof(*tags); ++i)
            for (size_t j = 0; j < sizeof(edges) / sizeof(*edges); ++j) {
                uint32_t value = ff_wav_codec_get_id(tags[i], edges[j]);
                fwrite(&value, sizeof(value), 1, stdout);
            }
    } else if (!strcmp(argv[1], "read")) {
        assert(argc == 9);
        s->iformat = av_find_input_format("wav");
        read_descriptor(s, p, argv + 2);
    } else {
        assert(argc == 18 && !strcmp(argv[1], "write"));
        s->oformat = av_guess_format("wav", NULL, NULL);
        write_descriptor(s, p, argv + 2);
    }
    avcodec_parameters_free(&p);
    avformat_free_context(s);
    return 0;
}
