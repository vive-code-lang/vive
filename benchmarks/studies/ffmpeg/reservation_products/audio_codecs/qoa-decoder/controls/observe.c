#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint8_t *p;size_t n,index,chunk; } Stream;
static int input(void *cookie,uint8_t *out,int n){
    Stream *s=cookie;size_t left=s->n-s->index;if(!left)return AVERROR_EOF;
    if(n>left)n=left;if(n>s->chunk)n=s->chunk;memcpy(out,s->p+s->index,n);s->index+=n;return n;
}
static int64_t seek(void *cookie,int64_t offset,int whence){
    Stream *s=cookie;if(whence==AVSEEK_SIZE)return s->n;
    if(whence==SEEK_CUR)offset+=s->index;
    if(whence==SEEK_END)offset+=s->n;
    if(offset<0||offset>s->n)return AVERROR(EINVAL);
    s->index=offset;return offset;
}
int main(int argc,char **argv){
    if(argc!=7)return 1;int force=atoi(argv[2]),seekable=atoi(argv[3]);
    int64_t seek_us=strtoll(argv[5],NULL,10);
    FILE *f=fopen(argv[1],"rb"),*out=fopen(argv[6],"wb");if(!f||!out)return 2;fseek(f,0,SEEK_END);
    Stream stream={.n=ftell(f),.chunk=atoi(argv[4])};rewind(f);stream.p=av_mallocz(stream.n+AV_INPUT_BUFFER_PADDING_SIZE);
    if(fread(stream.p,1,stream.n,f)!=stream.n)return 3;fclose(f);
    AVProbeData pd={.filename="",.buf=stream.p,.buf_size=stream.n};int score=0;
    const AVInputFormat *detected=av_probe_input_format3(&pd,1,&score);printf("probe %s %d\n",detected?detected->name:"-",score);
    AVFormatContext *ctx=avformat_alloc_context();AVIOContext *io=avio_alloc_context(av_malloc(37),37,0,&stream,input,NULL,seekable?seek:NULL);
    ctx->pb=io;ctx->flags|=AVFMT_FLAG_CUSTOM_IO;
    int ret=avformat_open_input(&ctx,NULL,force?av_find_input_format("qoa"):NULL,NULL);printf("open %d\n",ret);
    if(ret>=0){
        AVStream *st=ctx->streams[0];printf("stream %d %d %d %d %"PRId64"\n",st->codecpar->ch_layout.nb_channels,st->codecpar->sample_rate,st->time_base.num,st->time_base.den,st->duration);
        AVCodecContext *dec=avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_QOA));avcodec_parameters_to_context(dec,st->codecpar);
        dec->thread_count=1;if(avcodec_open2(dec,NULL,NULL)<0)return 4;
        AVPacket *pkt=av_packet_alloc();AVFrame *frame=av_frame_alloc();
        for(int pass=0;pass<2;pass++){
            while((ret=av_read_frame(ctx,pkt))>=0){
                printf("packet %d %"PRId64" %"PRId64" %"PRId64" %d\n",pass,pkt->pos,pkt->pts,pkt->duration,pkt->size);
                int code=avcodec_send_packet(dec,pkt);if(code>=0)code=avcodec_receive_frame(dec,frame);
                if(code<0){printf("decoder %d\n",code);break;}
                printf("audio %d %d %d %d\n",pass,frame->ch_layout.nb_channels,frame->sample_rate,frame->nb_samples);
                if(!pass&&fwrite(frame->data[0],2,frame->ch_layout.nb_channels*frame->nb_samples,out)!=(size_t)frame->ch_layout.nb_channels*frame->nb_samples)return 5;
                av_frame_unref(frame);av_packet_unref(pkt);
            }
            printf("end %d %d\n",pass,ret);
            if(pass||seek_us<0)break;
            int64_t ts=av_rescale_q(seek_us,AV_TIME_BASE_Q,st->time_base);
            ret=av_seek_frame(ctx,0,ts,AVSEEK_FLAG_BACKWARD);printf("seek %"PRId64" %d\n",ts,ret);if(ret<0)break;
            avcodec_flush_buffers(dec);
        }
        av_packet_free(&pkt);av_frame_free(&frame);avcodec_free_context(&dec);avformat_close_input(&ctx);
    }
    av_freep(&io->buffer);avio_context_free(&io);av_free(stream.p);fclose(out);return 0;
}
