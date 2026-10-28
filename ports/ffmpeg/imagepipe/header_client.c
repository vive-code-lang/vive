/* Observe the original AVFormat registry on a borrowed, non-seekable AVIO. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/codec.h"
#include "libavformat/avformat.h"
#include "libavformat/internal.h"
#include "libavformat/demux.h"
#include "libavformat/img2.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

static int fail_stream, stream_calls;
AVStream *__real_avformat_new_stream(AVFormatContext *, const AVCodec *);
AVStream *__wrap_avformat_new_stream(AVFormatContext *ctx, const AVCodec *codec)
{
    stream_calls++;
    return fail_stream ? NULL : __real_avformat_new_stream(ctx,codec);
}
static int read_eof(void *opaque, uint8_t *data, int size)
{
    return AVERROR_EOF;
}
static int capture(const char *name, int mode)
{
    const AVInputFormat *fmt=av_find_input_format(name);
    if (!fmt || ffifmt(fmt)->read_header!=ff_img_read_header) return 1;
    uint8_t *buffer=av_malloc(4096);
    AVIOContext *io=avio_alloc_context(buffer,4096,0,NULL,read_eof,NULL,NULL);
    AVFormatContext *ctx=avformat_alloc_context();
    if (!ctx || !io) return 1;
    ctx->pb=io;
    AVDictionary *opts=NULL;
    if (mode==1 || mode==4 || mode==5) {
        av_dict_set(&opts,"framerate","30000/1001",0);
        av_dict_set(&opts,"pixel_format","yuv444p",0);
        av_dict_set(&opts,"video_size","17x9",0);
    }
    if (mode==2) av_dict_set(&opts,"pixel_format","invalid_imagepipe_pixel",0);
    if (mode==4 || mode==5) ctx->audio_codec_id=AV_CODEC_ID_PCM_S16LE;
    if (mode==5 || mode==6) ctx->video_codec_id=AV_CODEC_ID_RAWVIDEO;
    if (mode==7) av_dict_set(&opts,"video_size","0x0",0);
    if (mode==8) av_dict_set(&opts,"framerate","24000/1001",0);
    stream_calls=0;fail_stream=(mode==3);
    int ret=avformat_open_input(&ctx,"image.pipe",fmt,&opts);
    printf("%s %d %d %d",name,mode,ret,stream_calls);
    if (ret==0) {
        AVStream *st=ctx->streams[0];AVCodecParameters *c=st->codecpar;
        VideoDemuxData *img=ctx->priv_data;
        printf(" %d %d %d %d %d %d %d %d %u %d %d %d %d %d %d %d %d %d %d",
               ctx->ctx_flags,st->time_base.num,st->time_base.den,
               st->avg_frame_rate.num,st->avg_frame_rate.den,
               st->r_frame_rate.num,st->r_frame_rate.den,st->pts_wrap_bits,ctx->nb_streams,
               ffstream(st)->need_parsing,c->codec_type,c->codec_id,c->format,c->width,c->height,
               img->is_pipe,img->img_number,img->img_count,av_dict_count(opts));
    }
    putchar('\n');av_dict_free(&opts);avformat_close_input(&ctx);
    av_freep(&io->buffer);avio_context_free(&io);return 0;
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i=1;i<argc;i++) for(int mode=0;mode<9;mode++)
        if(capture(argv[i],mode))return 1;
    return 0;
}
