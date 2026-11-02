/* Time the registered libavformat output path with original packets resident. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
#include <libavcodec/packet.h>
#include <libavformat/avformat.h>
#include <libavutil/mem.h>
typedef struct Clip {
    AVPacket **packets;
    int count;
    AVCodecParameters *parameters;
} Clip;
static void ok(int result) { if (result<0) { fprintf(stderr,"%d\n",result); exit(2); } }
static int capture;
static int sink(void *count,const uint8_t *data,int bytes) {
    if(capture)fwrite(data,1,bytes,stdout); *(int64_t*)count+=bytes;return bytes;
}
static Clip load(const char *path) {
    AVFormatContext *in=NULL;Clip clip={0};
    ok(avformat_open_input(&in,path,NULL,NULL));ok(avformat_find_stream_info(in,NULL));
    int video=av_find_best_stream(in,AVMEDIA_TYPE_VIDEO,-1,-1,NULL,0);ok(video);
    clip.parameters=avcodec_parameters_alloc();
    ok(avcodec_parameters_copy(clip.parameters,in->streams[video]->codecpar));
    for (;;) {
        AVPacket *pkt=av_packet_alloc();
        int ret=av_read_frame(in,pkt);
        if (ret<0) {av_packet_free(&pkt);if(ret!=AVERROR_EOF)ok(ret);break;}
        if(pkt->stream_index!=video){av_packet_free(&pkt);continue;}
        pkt->stream_index=0;
        av_packet_rescale_ts(pkt,in->streams[video]->time_base,(AVRational){1,100});
        clip.packets=av_realloc_array(clip.packets,clip.count+1,sizeof(*clip.packets));
        clip.packets[clip.count++]=pkt;
    }
    avformat_close_input(&in);return clip;
}
static int64_t issue(Clip *clips,int count) {
    int64_t bytes=0;
    for(int i=0;i<count;i++){
        AVFormatContext *ctx=NULL;ok(avformat_alloc_output_context2(&ctx,NULL,"gif",NULL));
        AVStream *st=avformat_new_stream(ctx,NULL);if(!st)exit(3);
        ok(avcodec_parameters_copy(st->codecpar,clips[i].parameters));st->time_base=(AVRational){1,100};
        ctx->flags|=AVFMT_FLAG_CUSTOM_IO|AVFMT_FLAG_BITEXACT;
        ctx->pb=avio_alloc_context(av_malloc(32768),32768,1,&bytes,NULL,sink,NULL);
        if(!ctx->pb)exit(4);
        ok(avformat_write_header(ctx,NULL));
        for(int n=0;n<clips[i].count;n++)ok(av_write_frame(ctx,clips[i].packets[n]));
        ok(av_write_trailer(ctx));avio_flush(ctx->pb);
        av_freep(&ctx->pb->buffer);avio_context_free(&ctx->pb);avformat_free_context(ctx);
    }
    return bytes;
}
static uint64_t now(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc<3)return 1;
    capture=!strcmp(argv[1],"--capture");
    int reps=capture?0:atoi(argv[1]),count=argc-2,packets=0;Clip *clips=av_calloc(count,sizeof(*clips));
    for(int n=0;n<count;n++){clips[n]=load(argv[n+2]);packets+=clips[n].count;}
    int64_t one=issue(clips,count),all=0;uint64_t start=now();
    for(int n=0;n<reps;n++)all+=issue(clips,count);
    uint64_t elapsed=now()-start;if(all!=reps*one)return 5;
    if(!capture)printf("%d %d %"PRId64" %"PRIu64"\n",count,reps*packets,all,elapsed);
    for(int n=0;n<count;n++){for(int j=0;j<clips[n].count;j++)av_packet_free(&clips[n].packets[j]);av_freep(&clips[n].packets);avcodec_parameters_free(&clips[n].parameters);}
    av_free(clips);return 0;
}
