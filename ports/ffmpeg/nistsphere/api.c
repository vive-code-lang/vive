/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define INPUT_FORMAT "nistsphere"
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/file.h"
#include "libavutil/mem.h"

typedef struct Input { const uint8_t *data; size_t size; int64_t at; int quantum, seeks; } Input;

static int read_input(void *opaque, uint8_t *dst, int n)
{
    Input *in = opaque;
    n = FFMIN(FFMIN(n, in->quantum), in->size - in->at);
    if (!n) return AVERROR_EOF;
    memcpy(dst, in->data + in->at, n);
    in->at += n;
    return n;
}

static int64_t seek_input(void *opaque, int64_t off, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE) return in->size;
    if (whence == SEEK_CUR) off += in->at;
    else if (whence == SEEK_END) off += in->size;
    else if (whence != SEEK_SET) return AVERROR(EINVAL);
    if (off < 0 || off > in->size) return AVERROR(EINVAL);
    in->seeks++;
    return in->at = off;
}

static void probe(const char *name, const uint8_t *buf, int n)
{
    uint8_t *padded = av_mallocz(n + AVPROBE_PADDING_SIZE);
    memcpy(padded, buf, n);
    AVProbeData p = { .buf = padded, .buf_size = n, .filename = name };
    const FFInputFormat *demuxer = ffifmt(av_find_input_format(INPUT_FORMAT));
    int score = 0;
    const AVInputFormat *matched = av_probe_input_format3(&p, 1, &score);
    printf("probe %d public %s %d\n", demuxer->read_probe(&p), matched ? matched->name : "none", score);
    av_free(padded);
}

int main(int argc, char **argv)
{
    if (argc < 4) return 2;
    uint8_t *bytes = NULL; size_t size = 0;
    if (av_file_map(argv[2], &bytes, &size, 0, NULL) < 0) return 1;
    av_log_set_level(AV_LOG_ERROR);
    if (!strcmp(argv[1], "probe")) {
        probe("", bytes, FFMIN(size, strtoul(argv[3], NULL, 10)));
        av_file_unmap(bytes, size);
        return 0;
    }
    if (argc != 7 || strcmp(argv[1], "io")) return 2;
    Input input = { bytes, size, 0, atoi(argv[3]), 0 };
    AVIOContext *io = avio_alloc_context(av_malloc(512), 512, 0, &input, read_input, NULL,
                                          atoi(argv[4]) ? seek_input : NULL);
    AVFormatContext *s = avformat_alloc_context();
    s->pb = io;
    const AVInputFormat *fmt = atoi(argv[5]) ? av_find_input_format(INPUT_FORMAT) : NULL;
    int ret = avformat_open_input(&s, NULL, fmt, NULL);
    printf("open %d\n", ret);
    if (ret >= 0) {
        AVStream *st = s->streams[0]; AVCodecParameters *par = st->codecpar;
        printf("stream %s %d %d %d %d %"PRId64" %d/%d start %"PRId64"\n",
               avcodec_get_name(par->codec_id), par->ch_layout.nb_channels, par->sample_rate,
               par->bits_per_coded_sample, par->block_align, st->duration, st->time_base.num,
               st->time_base.den, avio_tell(s->pb));
        const AVDictionaryEntry *tag = NULL;
        while ((tag = av_dict_iterate(s->metadata, tag))) printf("tag %s=%s\n", tag->key, tag->value);
        long long ts = atoll(argv[6]);
        if (ts >= 0) printf("seek %d\n", av_seek_frame(s, 0, ts, AVSEEK_FLAG_BACKWARD));
        AVPacket *pkt = av_packet_alloc();
        for (int i = 0; i < 3 && (ret = av_read_frame(s, pkt)) >= 0; i++) {
            printf("packet %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d ",
                   pkt->pts, pkt->dts, pkt->duration, pkt->pos, pkt->size);
            for (int j = 0; j < pkt->size; j++) printf("%02x", pkt->data[j]);
            putchar('\n');
            av_packet_unref(pkt);
        }
        av_packet_free(&pkt);
        avformat_close_input(&s);
    }
    printf("transport %"PRId64" %d\n", input.at, input.seeks);
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_file_unmap(bytes, size);
    return 0;
}


int ff_alloc_extradata(AVCodecParameters *, int);
int nist_test_ff_alloc_extradata(AVCodecParameters *par, int size)
{
    if (getenv("NIST_FAIL_EXTRA") && par->codec_id == AV_CODEC_ID_SHORTEN && size == 1) {
        fprintf(stderr, "Sphere Shorten extradata allocation failed\n");
        return AVERROR(ENOMEM);
    }
    return ff_alloc_extradata(par, size);
}

int av_dict_set(AVDictionary **, const char *, const char *, int);
int nist_test_av_dict_set(AVDictionary **dict, const char *key, const char *value, int flags)
{
    if (getenv("NIST_FAIL_TAG") && (flags & AV_DICT_APPEND) && !strcmp(key, "after")) {
        fprintf(stderr, "Sphere metadata append failed\n");
        return AVERROR(ENOMEM);
    }
    return av_dict_set(dict, key, value, flags);
}
