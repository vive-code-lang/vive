/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
 * Test-only public libavformat controls for indexed seeks and real OpenDML. */
#define _POSIX_C_SOURCE 200809L
#include <libavformat/avformat.h>
#include <libavutil/error.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct Sparse { int fd; int64_t pos, end; };
static int write_sparse(void *ctx,const uint8_t *data,int n)
{
    struct Sparse *s=ctx;
    static const uint8_t zero[65536];
    if (s->pos<s->end || (size_t)n>sizeof zero || memcmp(data,zero,n)) {
        if (pwrite(s->fd,data,n,s->pos)!=n) return AVERROR(EIO);
    }
    s->pos+=n;
    if (s->pos>s->end) s->end=s->pos;
    return n;
}
static int64_t seek_sparse(void *ctx,int64_t off,int whence)
{
    struct Sparse *s=ctx;
    if (whence==AVSEEK_SIZE) return s->end;
    if (whence==SEEK_CUR) off+=s->pos;
    else if (whence==SEEK_END) off+=s->end;
    else if (whence!=SEEK_SET) return AVERROR(EINVAL);
    if (off<0) return AVERROR(EINVAL);
    return s->pos=off;
}

static int sparse_remux(AVFormatContext *in,const char *out)
{
    AVFormatContext *dst=NULL;
    AVPacket *pkt=NULL;
    struct Sparse s={.fd=-1};
    int ret=avformat_alloc_output_context2(&dst,NULL,"avi",NULL);
    if (ret<0) return ret;
    if ((s.fd=open(out,O_WRONLY|O_CREAT|O_TRUNC,0666))<0) { ret=AVERROR(errno); goto done; }
    unsigned char *buf=av_malloc(65536);
    if (!buf) { ret=AVERROR(ENOMEM); goto done; }
    dst->pb=avio_alloc_context(buf,65536,1,&s,NULL,write_sparse,seek_sparse);
    if (!dst->pb) { av_free(buf); ret=AVERROR(ENOMEM); goto done; }
    dst->flags|=AVFMT_FLAG_CUSTOM_IO;
    /* AVI_MAX_RIFF_SIZE is the stock 1 GiB constant. The ordinary JUNK
     * padding puts valid packets on both sides without storing a gigabyte. */
    dst->metadata_header_padding=0x40000000-24000;
    for (unsigned i=0;i<in->nb_streams;++i) {
        AVStream *src=in->streams[i],*st=avformat_new_stream(dst,NULL);
        if (!st) { ret=AVERROR(ENOMEM); goto done; }
        if ((ret=avcodec_parameters_copy(st->codecpar,src->codecpar))<0) goto done;
        st->time_base=src->time_base;
        st->avg_frame_rate=src->avg_frame_rate;
        st->sample_aspect_ratio=src->sample_aspect_ratio;
        av_dict_copy(&st->metadata,src->metadata,0);
    }
    av_dict_copy(&dst->metadata,in->metadata,0);
    if ((ret=avformat_write_header(dst,NULL))<0) goto done;
    if (!(pkt=av_packet_alloc())) { ret=AVERROR(ENOMEM); goto done; }
    while ((ret=av_read_frame(in,pkt))>=0) {
        unsigned i=pkt->stream_index;
        av_packet_rescale_ts(pkt,in->streams[i]->time_base,dst->streams[i]->time_base);
        pkt->pos=-1;
        if ((ret=av_interleaved_write_frame(dst,pkt))<0) goto done;
    }
    if (ret!=AVERROR_EOF) goto done;
    ret=av_write_trailer(dst);
    avio_flush(dst->pb);
    if (ret>=0 && ftruncate(s.fd,s.end)) ret=AVERROR(errno);
done:
    if (dst->pb) { av_freep(&dst->pb->buffer); avio_context_free(&dst->pb); }
    if (s.fd>=0) close(s.fd);
    av_packet_free(&pkt);
    avformat_free_context(dst);
    return ret;
}

static int selected(AVFormatContext *in,AVPacket *pkt,int st,int64_t ts,int batch)
{
    int ret=av_seek_frame(in,st,ts,AVSEEK_FLAG_BACKWARD);
    if (ret<0) return ret;
    while ((ret=av_read_frame(in,pkt))>=0) {
        if (pkt->stream_index==st) {
            if (batch) printf("%d\n",pkt->size);
            if (fwrite(pkt->data,1,pkt->size,stdout)!=(size_t)pkt->size) ret=AVERROR(EIO);
            av_packet_unref(pkt);
            break;
        }
        av_packet_unref(pkt);
    }
    return ret;
}

int main(int argc,char **argv)
{
    if (argc<4) return 2;
    AVFormatContext *in=NULL;
    AVPacket *pkt=NULL;
    int ret=avformat_open_input(&in,argv[2],NULL,NULL);
    if (ret<0 || (ret=avformat_find_stream_info(in,NULL))<0) goto done;
    if (!strcmp(argv[1],"sparse") && argc==4) ret=sparse_remux(in,argv[3]);
    else if (!strcmp(argv[1],"seek") && argc==5) {
        if (!(pkt=av_packet_alloc())) { ret=AVERROR(ENOMEM); goto done; }
        ret=selected(in,pkt,atoi(argv[3]),strtoll(argv[4],NULL,10),0);
    } else if (!strcmp(argv[1],"batch")) {
        if (!(pkt=av_packet_alloc())) { ret=AVERROR(ENOMEM); goto done; }
        for (int i=3;i<argc && ret>=0;++i) {
            char *sep=strchr(argv[i],':');
            if (!sep) { ret=AVERROR(EINVAL); break; }
            ret=selected(in,pkt,atoi(argv[i]),strtoll(sep+1,NULL,10),1);
        }
    } else ret=AVERROR(EINVAL);
done:
    if (ret<0) { char msg[128]; av_strerror(ret,msg,sizeof msg); fprintf(stderr,"%s\n",msg); }
    av_packet_free(&pkt);
    avformat_close_input(&in);
    return ret<0;
}
