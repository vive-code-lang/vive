/* Source-bound public AVFormat client. Keep the first actual packet from each stream. */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/mem.h"

static unsigned target, calls, extras;
int __real_ff_alloc_extradata(AVCodecParameters *,int);
int __wrap_ff_alloc_extradata(AVCodecParameters *p,int n)
{
    unsigned i=++extras;
    const char *target=getenv("VIV_FORMAT_EXTRA_FAILURE");
    if (target && i==(unsigned)strtoul(target,NULL,10)) {
        fprintf(stderr,"FAULT extra=%u size=%d previous=%d present=%d\n",i,n,p->extradata_size,!!p->extradata);
        return AVERROR(ENOMEM);
    }
    return __real_ff_alloc_extradata(p,n);
}
static int probe(int spelling)
{
    uint8_t b[10+AVPROBE_PADDING_SIZE]={0};
    memcpy(b,"vividas03",9);
    if(spelling>=0 && spelling<9)b[spelling]^=1;
    const AVInputFormat *v=av_find_input_format("vividas");
    for(int i=0;i<=10;i++){
        AVProbeData pd={.filename="input.viv",.buf=b,.buf_size=i};
        int score=0,direct=ffifmt(v)->read_probe(&pd);
        const AVInputFormat *public=av_probe_input_format3(&pd,1,&score);
        printf("%d %d %d %s\n",i,direct,score,public?public->name:"-");
    }
    return 0;
}
int __real_av_get_packet(AVIOContext *, AVPacket *, int);
int __wrap_av_get_packet(AVIOContext *in, AVPacket *pkt, int length)
{
    ++calls;
    if (calls!=target) return __real_av_get_packet(in,pkt,length);
    int64_t before=avio_tell(in);
    av_max_alloc(1);
    int result=__real_av_get_packet(in,pkt,length);
    av_max_alloc(INT_MAX);
    fprintf(stderr,"FAULT get=%u required=%d returned=%d pos=%"PRId64",%"PRId64" size=%d ref=%d\n",
            calls,length,result,before,avio_tell(in),pkt->size,!!pkt->buf);
    return result;
}
typedef struct Held { AVPacket *p; uint8_t *copy; } Held;
static int save(Held *h,const AVPacket *p)
{
    if (h->p || !p->buf || !p->size) return 0;
    h->p=av_packet_alloc();h->copy=av_memdup(p->data,p->size);
    return h->p&&h->copy ? av_packet_ref(h->p,p) : AVERROR(ENOMEM);
}
static int check(const char *phase,Held *h)
{
    if (!h->p) return 0;
    int different=memcmp(h->p->data,h->copy,h->p->size)!=0;
    fprintf(stderr,"HOLD %s stream=%d size=%d pts=%"PRId64" pos=%"PRId64" refs=%d changed=%d\n",phase,h->p->stream_index,
            h->p->size,h->p->pts,h->p->pos,av_buffer_get_ref_count(h->p->buf),different);
    return different;
}
int main(int argc,char **argv)
{
    if(argc==3&&!strcmp(argv[1],"probe"))return probe(atoi(argv[2]));
    if(argc!=9)return 2;
    AVFormatContext *s=NULL; AVPacket *p=av_packet_alloc();Held h[3]={0};uint64_t nt=0,wire=0;int failures=0;
    FILE *bytes=fopen(argv[3],"wb");if(!bytes||!p)return 3;
    const char *path=argv[1];int find=atoi(argv[2]), seek_stream=atoi(argv[4]),at=atoi(argv[6]),limit=atoi(argv[7]);
    int64_t time=atoll(argv[5]); target=strtoul(argv[8],NULL,10);
    int ret=avformat_open_input(&s,path,av_find_input_format("vividas"),NULL);
    fprintf(stderr,"OPEN rc=%d streams=%u bytepos=%"PRId64"\n",ret,s?s->nb_streams:0,s?avio_tell(s->pb):-1);
    if (ret>=0&&find) {
        ret=avformat_find_stream_info(s,NULL);fprintf(stderr,"DISCOVER rc=%d streams=%u\n",ret,s->nb_streams);
    }
    if(s)for(unsigned i=0;i<s->nb_streams;i++) {
        const AVStream *st=s->streams[i];const AVCodecParameters *c=st->codecpar;
        fprintf(stderr,"STREAM i=%u codec=%d tb=%d/%d geometry=%dx%d rate=%d channels=%d extradata=%d\n",i,c->codec_id,
                st->time_base.num,st->time_base.den,c->width,c->height,c->sample_rate,c->ch_layout.nb_channels,c->extradata_size);
    }
    while(s&&nt<(unsigned)limit){
        if (seek_stream>=0&&nt==(unsigned)at) {
            int sr=seek_stream<10?av_seek_frame(s,seek_stream,time,AVSEEK_FLAG_BACKWARD):ffifmt(s->iformat)->read_seek(s,seek_stream-10,time,AVSEEK_FLAG_BACKWARD);
            fprintf(stderr,"SEEK stream=%d time=%"PRId64" result=%d cursor=%"PRId64"\n",seek_stream,time,sr,avio_tell(s->pb));
            for(int i=0;i<3;i++) failures+=check("seek",h+i);
        }
        ret=av_read_frame(s,p);if(ret<0)break;
        printf("%d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",p->stream_index,p->flags,p->size,p->pts,p->dts,p->duration,p->pos);
        if(fwrite(p->data,1,p->size,bytes)!=(size_t)p->size)return 4;
        if(p->stream_index<3&&save(&h[p->stream_index],p)<0)return 5;
        nt++;wire+=p->size;av_packet_unref(p);
    }
    if(s)fprintf(stderr,"TERMINAL n=%"PRIu64" size=%"PRIu64" ret=%d cursor=%"PRId64" eof=%d error=%d\n",nt,wire,ret,avio_tell(s->pb),s->pb->eof_reached,s->pb->error);
    avformat_close_input(&s);av_packet_free(&p);fclose(bytes);
    for(int i=0;i<3;i++){failures+=check("closed",h+i);av_packet_free(&h[i].p);av_free(h[i].copy);}
    return failures?9:0;
}
