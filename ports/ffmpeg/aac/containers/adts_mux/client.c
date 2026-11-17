/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/avutil.h"
#include "libavutil/mem.h"

static void diagnostic(void *ctx, int level, const char *fmt, va_list ap)
{
    if (level <= AV_LOG_ERROR) vfprintf(stderr, fmt, ap);
}

static int hex(const char *s, uint8_t *out)
{
    if (*s == '-') return 0;
    int n = strlen(s) / 2;
    for (int i = 0; i < n; ++i) {
        unsigned x = 0;
        if (sscanf(s + 2*i, "%2x", &x) != 1) return -1;
        out[i] = x;
    }
    return n;
}

static void print_hex(const uint8_t *bytes, int n)
{
    for (int i = 0; i < n; ++i) printf("%02x", bytes[i]);
}

struct Result {
    int calls, refuse;
    uint8_t *bytes;
    size_t size;
};

static int write_bytes(void *opaque, const uint8_t *buf, int n)
{
    struct Result *r = opaque;
    ++r->calls;
    printf("W %d %d", n, r->calls == r->refuse);
    if (r->calls == r->refuse) { puts(""); return AVERROR(EIO); }
    r->bytes = av_realloc(r->bytes, r->size+n+1);
    if (!r->bytes) return AVERROR(ENOMEM);
    if (n) memcpy(r->bytes+r->size, buf, n);
    r->size += n;
    puts("");
    return n;
}

int main(void)
{
    char line[850], side[660];
    int mode, header = -1;
    AVFormatContext *fmt = NULL;
    AVStream *st = NULL;
    struct Result out = {0};
    av_log_set_callback(diagnostic);
    while (fgets(line, sizeof(line), stdin)) {
        if (line[0] == 'I') {
            int mpeg, direct;
            if (sscanf(line, "I %659s %d %d %d %d", side, &mpeg, &direct, &out.refuse, &mode) != 5) return 2;
            if (avformat_alloc_output_context2(&fmt, NULL, "adts", NULL) < 0) return 2;
            st = avformat_new_stream(fmt, NULL);
            st->time_base = (AVRational){1,48000};
            st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
            st->codecpar->codec_id = AV_CODEC_ID_AAC;
            st->codecpar->sample_rate = 48000;
            av_channel_layout_default(&st->codecpar->ch_layout, 2);
            uint8_t config[330];
            int n = hex(side, config);
            if (n < 0) return 2;
            if (n) {
                st->codecpar->extradata = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
                if (!st->codecpar->extradata) return 2;
                memcpy(st->codecpar->extradata, config, n);
                st->codecpar->extradata_size = n;
            }
            fmt->pb = avio_alloc_context(av_malloc(31),31,1,&out,NULL,write_bytes,NULL);
            if (!fmt->pb) return 2;
            fmt->pb->direct = direct;
            fmt->flags |= AVFMT_FLAG_CUSTOM_IO;
            AVDictionary *opts = NULL;
            av_dict_set_int(&opts, "write_mpeg2", mpeg, 0);
            header = avformat_write_header(fmt, &opts);
            av_dict_free(&opts);
            printf("I %d\n", header);
        } else if (line[0] == 'P') {
            int n, deny = 0;
            if (sscanf(line,"P %d %659s %d",&n,side,&deny) < 2 || n < 0 || n > 17000) return 2;
            if (header < 0) continue;
            AVPacket *p = av_packet_alloc();
            if (!p || av_new_packet(p,n) < 0) return 2;
            for (int i=0; i<n; ++i) p->data[i] = i*31+17;
            uint8_t cfg[330];
            int size = hex(side,cfg);
            if (size) {
                uint8_t *extra = av_packet_new_side_data(p,AV_PKT_DATA_NEW_EXTRADATA,size);
                if (!extra) return 2;
                memcpy(extra,cfg,size);
            }
            if (deny) av_max_alloc(1);
            int ret = mode ? ffofmt(fmt->oformat)->write_packet(fmt,p) : av_write_frame(fmt,p);
            if (deny) av_max_alloc(INT_MAX);
            av_packet_free(&p);
            printf("P %d io=%d config=",ret,fmt->pb->error);
            print_hex(st->codecpar->extradata,st->codecpar->extradata_size);
            puts("");
        } else if (line[0] == 'T') {
            int ret = header >= 0 ? av_write_trailer(fmt) : header;
            avio_flush(fmt->pb);
            printf("T %d io=%d n=%zu ",ret,fmt->pb->error,out.size);
            print_hex(out.bytes,out.size);
            puts("");
            av_freep(&fmt->pb->buffer);
            avio_context_free(&fmt->pb);
            avformat_free_context(fmt);
            av_freep(&out.bytes);
            out = (struct Result){0};
            fmt = NULL;
        } else return 2;
    }
    return 0;
}
