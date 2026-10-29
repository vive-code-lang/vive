/* Reenter the publicly allocated SRT muxer during a real AVIO write or log callback. */
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/codec_id.h"
#include "libavformat/avformat.h"
#include "libavformat/mux.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct {
    AVFormatContext *s;
    AVPacket *nested;
    unsigned calls, trigger, refuse, depth, logs, fired;
    int nested_public, in_log;
    uint8_t bytes[65536];
    size_t length;
} Witness;

static Witness *active;

static void dump(const uint8_t *data, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        printf("%02x",data[i]);
}

static int dispatch(Witness *w, AVPacket *p, int use_public)
{
    return use_public ? av_write_frame(w->s,p) : ffofmt(w->s->oformat)->write_packet(w->s,p);
}

static void enter(Witness *w)
{
    if (w->fired || w->depth)
        return;
    w->fired = 1;
    w->depth++;
    int res = dispatch(w,w->nested,w->nested_public);
    w->depth--;
    printf("inner status=%d io=%d live_packet=%d pts=%" PRId64 "\n",res,w->s->pb->error,w->nested->size,w->nested->pts);
}

static int put(void *opaque, const uint8_t *data, int n)
{
    Witness *w = opaque;
    unsigned which = ++w->calls;
    printf("write=%u depth=%u count=%d bytes=",which,w->depth,n);
    dump(data,n);
    putchar('\n');
    if (which == w->refuse)
        return AVERROR(EIO);
    assert(n >= 0 && w->length + (size_t)n <= sizeof(w->bytes));
    memcpy(w->bytes+w->length,data,n);
    w->length += n;
    if (!w->in_log && which == w->trigger)
        enter(w);
    return n;
}

static void report(void *ctx,int level,const char *format,va_list ap)
{
    if (level > AV_LOG_WARNING)
        return;
    char buf[1024];
    vsnprintf(buf,sizeof(buf),format,ap);
    printf("log level=%d text=%s",level,buf);
    Witness *w=active;
    static const char prefix[] = "Insufficient timestamps in event number ";
    if (w && ctx==w->s && !strncmp(buf,prefix,sizeof(prefix)-1)) {
        ++w->logs;
        if (w->in_log && w->logs==w->trigger)
            enter(w);
    }
}

static AVPacket *cue(const char *s,int64_t pts,int64_t duration,int side)
{
    AVPacket *p=av_packet_alloc();
    assert(p && !av_new_packet(p,(int)strlen(s)));
    memcpy(p->data,s,p->size);
    p->pts=p->dts=pts;
    p->duration=duration;
    if (side >= 0) {
        uint8_t *q=av_packet_new_side_data(p,AV_PKT_DATA_SUBTITLE_POSITION,side);
        assert(q);
        memset(q,0,side);
        if (side==16)
            for (int i=0;i<4;i++)
                AV_WL32(q+i*4,i==0 ? (uint32_t)-3 : 300U+i);
    }
    return p;
}

static AVIOContext *output(Witness *w,int direct,int size)
{
    AVIOContext *io=avio_alloc_context(av_malloc(size),size,1,w,NULL,put,NULL);
    assert(io);
    io->direct=direct;
    return io;
}

int main(int argc,char **argv)
{
    if (argc!=14)return 2;
    int outer_public=atoi(argv[1]), nested_public=atoi(argv[2]), in_log=atoi(argv[3]);
    unsigned trigger=atoi(argv[4]),refuse=atoi(argv[5]);
    int direct=atoi(argv[6]),buffer=atoi(argv[7]),side=atoi(argv[8]),clear=atoi(argv[9]);
    int64_t stamp=strtoimax(argv[10],NULL,10),duration=strtoimax(argv[11],NULL,10);
    int codec=atoi(argv[12]),nested_side=atoi(argv[13]);
    Witness w={.trigger=trigger,.refuse=refuse,.in_log=in_log,.nested_public=nested_public};
    assert(!avformat_alloc_output_context2(&w.s,NULL,"srt",NULL));
    av_log_set_callback(report);
    active=&w;
    w.s->pb=output(&w,direct,buffer);
    w.s->flags |= AVFMT_FLAG_CUSTOM_IO;
    AVStream *stream=avformat_new_stream(w.s,NULL);
    assert(stream);
    stream->codecpar->codec_type=AVMEDIA_TYPE_SUBTITLE;
    stream->codecpar->codec_id=codec==0 ? AV_CODEC_ID_SUBRIP : codec==1 ? AV_CODEC_ID_TEXT : AV_CODEC_ID_ASS;
    printf("named=%s header-codec=%d\n",w.s->oformat->name,stream->codecpar->codec_id);
    int ret=avformat_write_header(w.s,NULL);
    printf("header=%d timebase=%d/%d\n",ret,stream->time_base.num,stream->time_base.den);
    if (ret>=0) {
        AVPacket *outer=cue("OUTER",stamp,duration,side);
        w.nested=cue("INNER",200,9,nested_side);
        AVPacket *tail=cue("TAIL",300,7,side);
        int r=dispatch(&w,outer,outer_public);
        avio_flush(w.s->pb);
        printf("outer status=%d io=%d physical=%zu\n",r,w.s->pb->error,w.length);
        if (clear && w.s->pb->error) {
            av_freep(&w.s->pb->buffer);
            avio_context_free(&w.s->pb);
            w.s->pb=output(&w,direct,buffer);
        }
        r=dispatch(&w,tail,outer_public);
        int trailer=av_write_trailer(w.s);
        avio_flush(w.s->pb);
        printf("tail status=%d trailer=%d io=%d bytes=%zu fired=%u logs=%u\n",r,trailer,w.s->pb->error,w.length,w.fired,w.logs);
        printf("wire ");dump(w.bytes,w.length);putchar('\n');
        av_freep(&w.s->pb->buffer);
        avio_context_free(&w.s->pb);
        avformat_free_context(w.s);w.s=NULL;
        AVPacket *keep[]={outer,w.nested,tail};
        for (int i=0;i<3;i++) {
            int n=keep[i]->size;
            printf("retained %d size=%d pts=%" PRId64 " bytes=",i,n,keep[i]->pts);
            dump(keep[i]->data,n);putchar('\n');
            av_packet_free(&keep[i]);
        }
    } else {
        av_freep(&w.s->pb->buffer);
        avio_context_free(&w.s->pb);
        avformat_free_context(w.s);
    }
    active=NULL;
    return 0;
}
