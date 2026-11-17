/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#define av_get_random_seed test_ogg_serial
#define av_mallocz test_ogg_calloc
#include "libavutil/internal.h"
#include "libavformat/oggenc.c"
#undef av_get_random_seed
#undef av_mallocz
extern void *av_mallocz(size_t);

static unsigned draws, allocated, deny;
uint32_t test_ogg_serial(void)
{
    /* The collision sequence from the original public Ogg serial experiment. */
    static const uint32_t tape[] = {0, 0, UINT32_MAX, 0, UINT32_MAX, 0x80000000};
    unsigned n = draws++;
    return n < FF_ARRAY_ELEMS(tape) ? tape[n] : 0xc0000000u + n;
}
void *test_ogg_calloc(size_t size)
{
    if (size == sizeof(OGGPageList) && ++allocated == deny)
        return NULL;
    return av_mallocz(size);
}

static void split(const uint8_t *data, int n, int first)
{
    const uint8_t *pos[3] = { NULL, NULL, NULL };
    int size[3] = {-71,-72,-73};
    int ret = avpriv_split_xiph_headers(data, n, first, pos, size);
    printf("xiph %d %d %d", n, first, ret);
    for (int i = 0; i < 3; ++i)
        printf(" %td:%d", pos[i] ? pos[i] - data : -1, size[i]);
    putchar('\n');
}

static int stream_state(int exact, int failure, int malformed, int repeat)
{
    AVFormatContext *s = NULL;
    if (avformat_alloc_output_context2(&s, NULL, "ogg", NULL) < 0 || avio_open_dyn_buf(&s->pb) < 0)
        return 1;
    s->flags |= exact ? AVFMT_FLAG_BITEXACT : 0;
    av_opt_set_int(s->priv_data, "serial_offset", INT_MAX, 0);
    for (int i = 0; i < 3; ++i) {
        AVStream *st = avformat_new_stream(s, NULL);
        if (!st) return 2;
        AVCodecParameters *p = st->codecpar;
        p->codec_type = AVMEDIA_TYPE_AUDIO;
        p->codec_id = i == 1 ? AV_CODEC_ID_OPUS : AV_CODEC_ID_FLAC;
        p->sample_rate = 44100;
        av_channel_layout_default(&p->ch_layout, 2);
        p->extradata_size = i == 1 ? 19 : 34;
        p->extradata = av_mallocz(p->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!p->extradata) return 3;
        if (i == 2 && malformed) {
            if (malformed == 1) p->codec_id = AV_CODEC_ID_VORBIS;
            if (malformed == 2) p->codec_id = AV_CODEC_ID_AAC;
            if (malformed == 3) p->extradata_size = 0;
        }
    }
    draws = allocated = 0;
    deny = failure;
    int ret = ogg_init(s);
    int header = ret < 0 ? ret : ogg_write_header(s);
    printf("init %d %d %d %d : %d %d %u %u", exact, failure, malformed, repeat, ret, header, draws, allocated);
    if (repeat && !ret)
        printf(" %d", ogg_init(s));
    for (size_t i = 0; i < s->nb_streams; ++i) {
        AVStream *st = s->streams[i];
        OGGStreamContext *os = st->priv_data;
        printf(" %u/%d/%d:%d,%d,%d", os ? os->serial_num : 0, st->time_base.num, st->time_base.den,
               !!os, os ? os->header_len[0] : 0, os ? os->header_len[1] : 0);
    }
    printf(" trailer:%d", ret < 0 ? ret : ogg_write_trailer(s));
    uint8_t *wire;
    int n = avio_close_dyn_buf(s->pb, &wire);
    printf(" bytes:%d\n", n);
    av_free(wire);
    s->pb = NULL;
    avformat_free_context(s);
    deny = 0;
    return 0;
}

static int arithmetic(enum AVCodecID codec, int index)
{
    const int64_t times[] = { INT64_MAX, INT64_MIN + 1, -1, INT64_MAX - 5,
                              INT64_MIN, INT64_C(2147483670), -400, 99 };
    AVFormatContext *s;
    if (avformat_alloc_output_context2(&s, NULL, "ogg", NULL) < 0 || avio_open_dyn_buf(&s->pb) < 0)
        return 1;
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return 2;
    st->codecpar->codec_id = codec;
    st->codecpar->sample_rate = 48000;
    st->codecpar->initial_padding = 312;
    st->time_base = (AVRational){1, codec == AV_CODEC_ID_OPUS ? 48000 : 25};
    OGGStreamContext *os = st->priv_data = av_mallocz(sizeof(*os));
    if (!os) return 3;
    os->serial_num = 123;
    os->last_granule = times[(index + 3) % 8];
    os->last_kf_pts = times[(index + 4) % 8];
    os->page.granule = os->last_granule;
    os->page.start_granule = times[(index + 5) % 8];
    os->page.size = os->page.segments_count = os->page.segments[0] = 1;
    os->isvp8 = codec == AV_CODEC_ID_VP8;
    os->kfgshift = codec == AV_CODEC_ID_THEORA ? (index % 2 ? 31 : 4) : 0;
    os->vrev = index % 3;
    AVPacket *pkt = av_packet_alloc();
    if (!pkt || av_new_packet(pkt, 1) < 0) return 4;
    pkt->data[0] = index % 2 ? 16 : 0;
    pkt->pts = times[index];
    pkt->duration = index % 2 ? -200 : 200;
    pkt->flags = index % 3 == 0 ? AV_PKT_FLAG_KEY : 0;
    int ret = ogg_write_packet(s, pkt);
    printf("arithmetic %d %d : %d %" PRId64 " %" PRId64 " %u ", codec, index, ret,
           os->last_granule, os->last_kf_pts, os->page_count);
    ret = ogg_write_trailer(s);
    uint8_t *wire;
    int n = avio_close_dyn_buf(s->pb, &wire);
    printf("%d %d ", ret, n);
    for (int i = 0; i < n; ++i) printf("%02x", wire[i]);
    putchar('\n');
    av_free(wire);
    s->pb = NULL;
    av_packet_free(&pkt);
    avformat_free_context(s);
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 2 && !strcmp(argv[1], "allocation")) {
        for (int failure = 1; failure <= 7; ++failure)
            if (stream_state(1, failure, 0, 0)) return 2;
        const enum AVCodecID kinds[] = {AV_CODEC_ID_THEORA, AV_CODEC_ID_VP8, AV_CODEC_ID_OPUS, AV_CODEC_ID_FLAC};
        for (int k = 0; k < 4; ++k)
            for (int i = 0; i < 8; ++i)
                if (arithmetic(kinds[k], i)) return 4;
        return 0;
    }
    uint8_t data[1024 + AV_INPUT_BUFFER_PADDING_SIZE];
    for (int k = 0; k < 8; ++k) {
        for (int i = 0; i < (int)sizeof(data); ++i) data[i] = i * 37 + 8;
        if (k < 4) {
            data[0] = 2;
            data[1] = k < 2 ? 255 : 0;
            data[2] = k % 2 ? 255 : 21;
            data[3] = k == 1 ? 255 : 3;
        } else {
            int first = k % 2 ? 42 : 30;
            AV_WB16(data, first);
            AV_WB16(data + first + 2, k > 5 ? 900 : 7);
            if (k <= 5) AV_WB16(data + first + 11, 19);
        }
        for (int cap = -1; cap < 1024; cap += cap < 70 ? 1 : 29)
            split(data, cap, k % 2 ? 42 : 30);
    }
    for (int exact = 0; exact <= 1; ++exact)
        for (int malformed = 0; malformed < 4; ++malformed)
            if (stream_state(exact, 0, malformed, !malformed)) return 3;
    return ferror(stdout);
}
