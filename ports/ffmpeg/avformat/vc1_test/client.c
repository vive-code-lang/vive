/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct Memory {
    uint8_t *bytes;
    int length, pos, chunk;
} Memory;

static int read_memory(void *opaque, uint8_t *dst, int n)
{
    Memory *m = opaque;
    n = FFMIN(m->chunk, FFMIN(n, m->length - m->pos));
    if (!n) return AVERROR_EOF;
    memcpy(dst, m->bytes + m->pos, n);
    m->pos += n;
    return n;
}

static int64_t seek_memory(void *opaque, int64_t pos, int whence)
{
    Memory *m = opaque;
    if (whence == AVSEEK_SIZE) return m->length;
    if (whence == SEEK_CUR) pos += m->pos;
    if (whence == SEEK_END) pos += m->length;
    if (pos < 0 || pos > m->length) return AVERROR(EIO);
    return m->pos = pos;
}

static void demux(const FFInputFormat *fmt, Memory *m, int trial)
{
    AVFormatContext *s = avformat_alloc_context();
    AVPacket *pkt = av_packet_alloc();
    AVProbeData data = { .buf = m->bytes, .buf_size = m->length };
    s->iformat = &fmt->p;
    s->pb = avio_alloc_context(av_malloc(32), 32, 0, m, read_memory, NULL,
                               trial & 1 ? seek_memory : NULL);
    int score = fmt->read_probe(&data);
    if (trial == 2) av_max_alloc(8);
    int status = fmt->read_header(s);
    av_max_alloc(SIZE_MAX);
    printf("H %d %d %"PRId64" %u", score, status, avio_tell(s->pb), s->nb_streams);
    if (s->nb_streams) {
        AVStream *st = s->streams[0];
        AVCodecParameters *p = st->codecpar;
        printf(" %d %d %d %d %d/%d %"PRId64" %d", p->codec_type, p->codec_id, p->width, p->height,
               st->time_base.num, st->time_base.den, st->duration, p->extradata_size);
        if (p->extradata_size > 0) fwrite(p->extradata, 1, p->extradata_size, stdout);
    }
    puts("");
    if (status == 0) {
        for (int i = 0; i < 4; i++) {
            if (trial == 3 && i == 0) av_max_alloc(8);
            int ret = fmt->read_packet(s, pkt);
            av_max_alloc(SIZE_MAX);
            printf("P %d %"PRId64" %d %"PRId64" %"PRId64" %d ", ret, avio_tell(s->pb),
                   pkt->flags, pkt->pts, pkt->pos, pkt->size);
            if (pkt->size > 0) fwrite(pkt->data, 1, pkt->size, stdout);
            puts("");
            av_packet_unref(pkt);
            if (ret < 0) break;
        }
    }
    av_packet_free(&pkt);
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
}

static int mux(int missing)
{
    const FFOutputFormat *fmt = ffofmt(av_guess_format("vc1test", NULL, NULL));
    for (int trial = 0; trial < (missing ? 1 : 48); trial++) {
        AVFormatContext *s = NULL;
        if (avformat_alloc_output_context2(&s, &fmt->p, NULL, NULL) < 0) return 1;
        AVStream *st = avformat_new_stream(s, NULL);
        AVPacket *pkt = av_packet_alloc();
        st->codecpar->codec_type = AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = AV_CODEC_ID_WMV3;
        st->codecpar->height = 16 + trial;
        st->codecpar->width = 32 + trial;
        st->avg_frame_rate = (AVRational){ (trial / 3) % 3, trial % 3 == 0 ? 0 : 25 + trial };
        if (!missing) {
            st->codecpar->extradata_size = trial % 6;
            st->codecpar->extradata = av_mallocz(6 + AV_INPUT_BUFFER_PADDING_SIZE);
            AV_WB32(st->codecpar->extradata, 0xb4129d00 + trial);
        }
        if (avio_open_dyn_buf(&s->pb) < 0) return 1;
        if (trial & 1) s->pb->seekable = 0;
        int status = fmt->write_header(s);
        printf("W %d %d/%d %"PRId64"\n", status, st->time_base.num, st->time_base.den, avio_tell(s->pb));
        if (!missing && status == 0) {
            for (int n = 0; n < 4; n++) {
                av_new_packet(pkt, n * 3);
                for (int k = 0; k < pkt->size; k++) pkt->data[k] = 0x90 + n + k;
                pkt->pts = n == 0 ? AV_NOPTS_VALUE : n == 1 ? -13 : (UINT64_C(1)<<32) + 3*n;
                pkt->flags = (n & 1) ? AV_PKT_FLAG_KEY : 0;
                printf("A %d\n", fmt->write_packet(s, pkt));
                av_packet_unref(pkt);
            }
            printf("T %d\n", fmt->write_trailer(s));
        }
        uint8_t *wire = NULL;
        int size = avio_close_dyn_buf(s->pb, &wire);
        s->pb = NULL;
        printf("B %d ", size);
        fwrite(wire, 1, size, stdout);
        puts("");
        av_free(wire);
        av_packet_free(&pkt);
        avformat_free_context(s);
        if (missing && status != AVERROR_INVALIDDATA) return 1;
    }
    return 0;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_ERROR);
    if (argc > 1) return mux(!strcmp(argv[1], "missing"));
    const FFInputFormat *fmt = ffifmt(av_find_input_format("vc1test"));
    uint8_t head[6];
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        Memory m = { .length = AV_RB32(head), .chunk = 1 + head[4] };
        m.bytes = av_mallocz(m.length + AVPROBE_PADDING_SIZE);
        if (!m.bytes || fread(m.bytes, 1, m.length, stdin) != m.length) return 1;
        demux(fmt, &m, head[5]);
        av_free(m.bytes);
    }
    return ferror(stdout) != 0;
}
