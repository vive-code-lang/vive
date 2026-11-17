/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/avstring.h"
#include "libavutil/mem.h"

struct Input {
    const uint8_t *data;
    int size, pos, chunk, refuse, calls, seeks;
};

static int read_part(void *opaque, uint8_t *dst, int n)
{
    struct Input *in = opaque;
    ++in->calls;
    if (in->refuse >= 0 && in->pos >= in->refuse) return AVERROR(EIO);
    if (in->pos >= in->size) return AVERROR_EOF;
    n = FFMIN(n, FFMIN(in->chunk, in->size - in->pos));
    if (in->refuse >= 0) n = FFMIN(n, in->refuse-in->pos);
    memcpy(dst, in->data+in->pos, n);
    in->pos += n;
    return n;
}

static int64_t seek_to(void *opaque, int64_t at, int whence)
{
    struct Input *in = opaque;
    ++in->seeks;
    if (whence == AVSEEK_SIZE) return in->size;
    if (whence == SEEK_CUR) at += in->pos;
    if (whence == SEEK_END) at += in->size;
    if (at < 0 || at > in->size) return AVERROR(EINVAL);
    return in->pos = at;
}

static void bytes(const uint8_t *p, int n)
{
    for (int i=0; i<n; ++i) printf("%02x",p[i]);
}

static void probe(const AVInputFormat *fmt, const uint8_t *data, int n)
{
    AVProbeData p = {.filename="", .buf=(uint8_t *)data, .buf_size=n};
    int score = ffifmt(fmt)->read_probe(&p);
    int best;
    const AVInputFormat *chosen = av_probe_input_format3(&p,1,&best);
    printf("B %d best=%s/%d\n",score,chosen ? chosen->name : "-",best);
}

static void packets(const AVInputFormat *format, int packet_size, const uint8_t *data, int n,
                    int chunk, int seek, int fail, int limit, int raw)
{
    struct Input in = {data,n,0,chunk,fail,0,0};
    AVFormatContext *s = avformat_alloc_context();
    AVIOContext *pb = avio_alloc_context(av_malloc(37),37,0,&in,read_part,NULL,seek?seek_to:NULL);
    s->pb=pb;
    s->flags |= AVFMT_FLAG_CUSTOM_IO;
    s->probesize=limit;
    AVDictionary *opts=NULL;
    if (packet_size) av_dict_set_int(&opts,"raw_packet_size",packet_size,0);
    int ret=avformat_open_input(&s,NULL,format,&opts);
    av_dict_free(&opts);
    printf("I %d at=%"PRId64" error=%d calls=%d seeks=%d",ret,avio_tell(pb),pb->error,in.calls,in.seeks);
    if (ret >= 0) {
        AVStream *st=s->streams[0];
        printf(" codec=%d clock=%d/%d",st->codecpar->codec_id,st->time_base.num,st->time_base.den);
    }
    puts("");
    if (ret >= 0) {
        AVPacket *p=av_packet_alloc();
        for (;;) {
            ret=raw ? ffifmt(format)->read_packet(s,p) : av_read_frame(s,p);
            printf("P %d size=%d pos=%"PRId64" flags=%d pts=%"PRId64" dur=%"PRId64" at=%"PRId64" err=%d data=",
                   ret,p->size,p->pos,p->flags,p->pts,p->duration,avio_tell(pb),pb->error);
            bytes(p->data,p->size);
            printf(" event=%d",s->event_flags);
            const AVDictionaryEntry *entry=NULL;
            while ((entry=av_dict_iterate(s->metadata,entry))) {
                printf(" meta="); bytes((const uint8_t *)entry->key,strlen(entry->key));
                printf("/"); bytes((const uint8_t *)entry->value,strlen(entry->value));
            }
            puts("");
            av_packet_unref(p);
            if (ret < 0) break;
        }
        av_packet_free(&p);
    }
    printf("T reads=%d seeks=%d at=%d err=%d\n", in.calls,in.seeks,in.pos,pb->error);
    avformat_close_input(&s);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
}

int main(int argc, char **argv)
{
    const AVInputFormat *fmt=av_find_input_format(argc>1 ? argv[1] : "aac");
    int packet_size=argc>2 ? atoi(argv[2]) : 0;
    if (!fmt) return 2;
    av_log_set_level(AV_LOG_QUIET);
    char *line=NULL;
    size_t cap=0;
    while (getline(&line,&cap,stdin)>=0) {
        char *payload=strrchr(line,' ');
        if (!payload) return 2;
        *payload++=0;
        payload[strcspn(payload,"\n")]=0;
        int n = strcmp(payload,"-") ? strlen(payload)/2 : 0;
        uint8_t *data=av_mallocz(n+AVPROBE_PADDING_SIZE);
        if (!data) return 2;
        for (int i=0; i<n; ++i) {
            static const char hex[] = "0123456789abcdef";
            const char *hi = strchr(hex, payload[2*i]), *lo = strchr(hex, payload[2*i+1]);
            if (!hi || !lo) return 2;
            data[i] = ((hi - hex) << 4) | (lo - hex);
        }
        if (!strcmp(line,"B")) probe(fmt,data,n);
        else {
            int chunk,seek,fail,limit,raw;
            if (sscanf(line,"R %d %d %d %d %d",&chunk,&seek,&fail,&limit,&raw)!=5) return 2;
            packets(fmt,packet_size,data,n,chunk,seek,fail,limit,raw);
        }
        av_free(data);
    }
    free(line);
    return 0;
}
