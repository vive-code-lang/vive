#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <libavcodec/avcodec.h>
#include <libavutil/imgutils.h>
#include <libavutil/pixdesc.h>
static uint64_t now(void){struct timespec v;clock_gettime(CLOCK_MONOTONIC,&v);return (uint64_t)v.tv_sec*1000000000+v.tv_nsec;}
int main(int argc,char **argv){
    if(argc<5)return 1;
    int loops=atoi(argv[1]),chunk=atoi(argv[2]);const AVCodec *c=avcodec_find_decoder_by_name(argv[3]);if(!c)return 2;
    AVCodecContext *ctx=avcodec_alloc_context3(c);ctx->thread_count=1;if(avcodec_open2(ctx,c,NULL)<0)return 3;
    AVPacket *pkt=av_packet_alloc();AVFrame *f=av_frame_alloc();FILE *s=fopen(argv[4],"rb");if(!s)return 4;
    fseek(s,0,SEEK_END);long len=ftell(s);rewind(s);if(av_new_packet(pkt,len)<0||fread(pkt->data,1,len,s)!=(size_t)len)return 5;fclose(s);
    uint64_t frames=0,bytes=0,sum=0,t=0;
    for(int rep=-1;rep<loops;rep++){
        if(!rep){frames=bytes=sum=0;t=now();}
        if(chunk<0){
            if(avcodec_send_packet(ctx,pkt)<0||avcodec_receive_frame(ctx,f)<0)return 6;
            const AVPixFmtDescriptor *d=av_pix_fmt_desc_get(f->format);int n=av_pix_fmt_count_planes(f->format);
            for(int i=0;i<n;i++){
                int h=(i==1||i==2)?AV_CEIL_RSHIFT(f->height,d->log2_chroma_h):f->height,w=av_image_get_linesize(f->format,f->width,i);
                bytes+=(uint64_t)w*h;sum+=f->data[i][0]+f->data[i][(int64_t)(h-1)*f->linesize[i]+w-1];
            }
            frames++;av_frame_unref(f);
        }else{
            AVCodecParserContext *p=av_parser_init(c->id);if(!p)return 7;
            int used=0;
            while(used<len){
                int n=chunk?(len-used>chunk?chunk:len-used):len-used,size=0;uint8_t *out=NULL;
                int k=av_parser_parse2(p,ctx,&out,&size,pkt->data+used,n,used,used,used);
                if(k<0||(!k&&!size))return 8;used+=k;
                if(size){frames++;bytes+=size;sum+=out[0]+out[size-1];}
            }
            for(int j=0;j<2;j++){int size=0;uint8_t *out=NULL;av_parser_parse2(p,ctx,&out,&size,NULL,0,0,0,len);
                if(size){frames++;bytes+=size;sum+=out[0]+out[size-1];}}
            av_parser_close(p);
        }
    }
    printf("%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",now()-t,frames,bytes,sum);
    av_frame_free(&f);av_packet_free(&pkt);avcodec_free_context(&ctx);return 0;
}
