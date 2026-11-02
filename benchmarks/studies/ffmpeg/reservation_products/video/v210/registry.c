/* Exercise the installed AVCodec registration, including FFmpeg's actual SIMD dispatch. */
#include <libavcodec/avcodec.h>
#include <libavutil/cpu.h>
#include <libavutil/opt.h>
#include <libavutil/adler32.h>
#include <libavutil/intreadwrite.h>
#include <inttypes.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint32_t pixels(const AVFrame *frame) {
    uint32_t sum=1;
    for(int p=0;p<3;p++) {
        int bytes=(p?(frame->width+1)/2:frame->width)*2;
        for(int y=0;y<frame->height;y++)sum=av_adler32_update(sum,frame->data[p]+y*frame->linesize[p],bytes);
    }
    return sum;
}
static uint64_t now(clockid_t id) { struct timespec t; clock_gettime(id,&t); return t.tv_sec*1000000000ull+t.tv_nsec; }
static void decode(const char *name, int width,int height,int stride,unsigned tag,int size,int unalign,int count,int clocked) {
    const AVCodec *codec=avcodec_find_decoder_by_name(name); AVCodecContext *ctx=avcodec_alloc_context3(codec); AVFrame *frame=av_frame_alloc();AVPacket *pkt=av_packet_alloc();
    ctx->width=width;ctx->height=height;ctx->thread_count=1;ctx->codec_tag=tag;ctx->field_order=AV_FIELD_TT;
    if(!strcmp(name,"v210"))av_opt_set_int(ctx->priv_data,"custom_stride",stride,0);
    int init=avcodec_open2(ctx,codec,NULL);
    if(av_new_packet(pkt,size+unalign)<0)exit(81);pkt->data+=unalign;pkt->size=size;
    for(int i=0;i<size;i++)pkt->data[i]=(uint8_t)(i*71+(i>>4)*3+1);
    if(clocked && getenv("V210_INPUT")) { FILE *f=fopen(getenv("V210_INPUT"),"rb");if(!f || fread(pkt->data,1,size,f)!=(size_t)size || fgetc(f)!=EOF)exit(84);fclose(f); }
    if(tag==MKTAG('C','2','1','0')&&size>=64)memcpy(pkt->data,"INFO",4);
    uint64_t start,cpu;int sent=init,rec=init;uint32_t sum=0,flags=0;int retframes=0;
    if(clocked&&init>=0) for(int i=0;i<6;i++){ if(avcodec_send_packet(ctx,pkt)<0 || avcodec_receive_frame(ctx,frame)<0)exit(82);av_frame_unref(frame); }
    cpu=now(CLOCK_PROCESS_CPUTIME_ID);start=now(CLOCK_MONOTONIC_RAW);
    if(init>=0) for(int i=0;i<count;i++){sent=avcodec_send_packet(ctx,pkt);rec=avcodec_receive_frame(ctx,frame);if(rec>=0){retframes++;flags=frame->flags;if(i==count-1){if(clocked)break;sum=pixels(frame);}av_frame_unref(frame);}}
    uint64_t elapsed=now(CLOCK_MONOTONIC_RAW)-start,process=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    if(clocked && retframes==count)sum=pixels(frame);
    if(clocked) printf("%s %d %d %d %d %u %llu %llu\n",name,width,height,count,retframes,sum,(unsigned long long)elapsed,(unsigned long long)process);
    else printf("dec %s %d %d %d %u %d %d %d %d %d %d %u %u\n",name,width,height,stride,tag,size,unalign,init,sent,rec,retframes,sum,flags);
    av_packet_free(&pkt);av_frame_free(&frame);avcodec_free_context(&ctx);
}
static void encode(int width,int height,int depth,int count,int clocked) {
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_V210); AVCodecContext *ctx=avcodec_alloc_context3(codec);AVFrame *frame=av_frame_alloc();AVPacket *pkt=av_packet_alloc();
    ctx->width=width;ctx->height=height;ctx->thread_count=1;ctx->time_base=(AVRational){1,25};ctx->pix_fmt=depth==10?AV_PIX_FMT_YUV422P10:AV_PIX_FMT_YUV422P;int init=avcodec_open2(ctx,codec,NULL);
    frame->format=ctx->pix_fmt;frame->width=width;frame->height=height;if(av_frame_get_buffer(frame,0)<0)exit(80);
    for(int p=0;p<3;p++)for(int row=0;row<height;row++)for(int x=0;x<(p?(width+1)/2:width);x++){unsigned n=(((x+3)*51+p*119+row*131)^(x>>1)) & ((1U<<depth)-1);if(depth==10)AV_WN16(frame->data[p]+row*frame->linesize[p]+2*x,n);else frame->data[p][row*frame->linesize[p]+x]=n;}
    if(clocked && getenv("V210_INPUT")) { FILE *f=fopen(getenv("V210_INPUT"),"rb"); if(!f)exit(85); for(int p=0;p<3;p++) for(int row=0;row<height;row++){size_t n=(p?width/2:width)*(depth==10?2:1);if(fread(frame->data[p]+row*frame->linesize[p],1,n,f)!=n)exit(86);}if(fgetc(f)!=EOF)exit(87);fclose(f); }
    AVFrameSideData *side=av_frame_new_side_data(frame,AV_FRAME_DATA_A53_CC,3);memcpy(side->data,"abc",3);side=av_frame_new_side_data(frame,AV_FRAME_DATA_AFD,1);side->data[0]=12;
    int sent=init,rec=init,n=0,total=0;uint32_t sum=0,sidebits=0;
    if(clocked&&init>=0)for(int i=0;i<6;i++){if(avcodec_send_frame(ctx,frame)<0||avcodec_receive_packet(ctx,pkt)<0)exit(83);av_packet_unref(pkt);}
    uint64_t cpu=now(CLOCK_PROCESS_CPUTIME_ID),start=now(CLOCK_MONOTONIC_RAW);
    if(init>=0)for(int i=0;i<count;i++){frame->pts=i;sent=avcodec_send_frame(ctx,frame);rec=avcodec_receive_packet(ctx,pkt);if(rec>=0){n++;total=pkt->size;if(i==count-1){if(clocked)break;sum=av_adler32_update(1,pkt->data,pkt->size);size_t s1=0,s2=0;const uint8_t *a=av_packet_get_side_data(pkt,AV_PKT_DATA_A53_CC,&s1),*b=av_packet_get_side_data(pkt,AV_PKT_DATA_AFD,&s2);sidebits=(a&&s1==3&&!memcmp(a,"abc",3))|(b&&s2==1&&*b==12?2:0);}av_packet_unref(pkt);}}
    uint64_t elapsed=now(CLOCK_MONOTONIC_RAW)-start,process=now(CLOCK_PROCESS_CPUTIME_ID)-cpu;
    if(clocked && n==count)sum=av_adler32_update(1,pkt->data,pkt->size);
    if(clocked)printf("enc%d %d %d %d %d %u %llu %llu\n",depth,width,height,count,n,sum,(unsigned long long)elapsed,(unsigned long long)process);
    else printf("enc %d %d %d %d %d %d %d %d %u %u\n",width,height,depth,init,sent,rec,n,total,sum,sidebits);
    av_packet_free(&pkt);av_frame_free(&frame);avcodec_free_context(&ctx);
}
int main(int argc,char **argv){
    av_log_set_level(AV_LOG_QUIET); if(!strcmp(argv[1],"scalar"))av_force_cpu_flags(0);
    if(argc==6){int w=atoi(argv[3]),h=atoi(argv[4]),n=atoi(argv[5]); if(!strncmp(argv[2],"enc",3))encode(w,h,atoi(argv[2]+3),n,1);else decode(argv[2],w,h,0,0,((w+47)/48)*128*h,0,n,1);return 0;}
    int ws[]={2,4,6,7,12,18,23,26,48,50,122,192};
    for(unsigned i=0;i<sizeof(ws)/sizeof(ws[0]);i++){int w=ws[i],h=7,padded=((w+47)/48)*128*h,min=(w*h*8)/3,words=((w*2+2)/3)*4;
        encode(w,h,8,2,0);encode(w,h,10,2,0);
        for(int unalign=0;unalign<=1;unalign++){
            decode("v210",w,h,0,0,padded,unalign,2,0);decode("v210",w,h,0,MKTAG('C','2','1','0'),padded+64,unalign,1,0);
            for(int z=6;z<=24;z*=2)decode("v210",w,h,0,0,((w+z-1)/z)*z*8/3*h,unalign,1,0);
            decode("v210",w,h,words,0,words*h,unalign,1,0);
            decode("v210",w,h,words+3,0,(words+3)*h,unalign,1,0);
            decode("v210",w,h,-1,0,((w*h+5)/6)*16,unalign,1,0);
            decode("v210",w,h,0,MKTAG('b','x','y','2'),((w*h+5)/6)*16,unalign,1,0);
            for(int n=-1;n<=3;n++)decode("v210x",w,h,0,0,min+n,unalign,1,0);
        }
    }
    return 0;
}
