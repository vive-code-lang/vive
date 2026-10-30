/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavformat/avformat.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

#ifndef FILTER_NAME
#ifdef ANNEXB_TEST_VVC
#define FILTER_CODEC AV_CODEC_ID_VVC
#define FILTER_NAME "vvc_mp4toannexb"
#else
#define FILTER_CODEC AV_CODEC_ID_HEVC
#define FILTER_NAME "hevc_mp4toannexb"
#endif
#endif

static void view(char kind, int id, const AVPacket *p)
{
    size_t n;
    const uint8_t *extra = av_packet_get_side_data(p, AV_PKT_DATA_NEW_EXTRADATA, &n);
    fprintf(stderr,"%c\t%d\t%d\t%"PRId64"\t%"PRId64"\t%"PRId64"\t%d\t%d\t%zu\t",
            kind,id,p->size,p->pts,p->dts,p->duration,p->flags,p->side_data_elems,n);
    for (size_t i=0;i<n;++i)
        fprintf(stderr,"%02x",extra[i]);
    fputc('\n',stderr);
}

static int drain(AVCodecContext *codec, AVFrame *frame)
{
    int rc;
    while ((rc=avcodec_receive_frame(codec,frame))>=0) {
        rc=av_frame_apply_cropping(frame,AV_FRAME_CROP_UNALIGNED);
        if (rc<0)
            return rc;
        int size=av_image_get_buffer_size(frame->format,frame->width,frame->height,1);
        if (size<0)
            return size;
        uint8_t *data=av_malloc(size);
        if (!data)
            return AVERROR(ENOMEM);
        rc=av_image_copy_to_buffer(data,size,(const uint8_t *const *)frame->data,frame->linesize,
                                   frame->format,frame->width,frame->height,1);
        if (rc>=0) {
            fprintf(stderr,"F\t%d\t%d\t%d\t%d\n",frame->width,frame->height,frame->format,rc);
            fwrite(data,1,rc,stdout);
        }
        av_free(data);
        av_frame_unref(frame);
        if (rc<0)
            return rc;
    }
    return rc;
}

static int frames(AVFormatContext *format, int stream)
{
    const AVCodec *decoder=avcodec_find_decoder(FILTER_CODEC);
    AVCodecContext *codec=avcodec_alloc_context3(decoder);
    AVPacket *pkt=av_packet_alloc();
    AVFrame *frame=av_frame_alloc();
    int rc=avcodec_parameters_to_context(codec,format->streams[stream]->codecpar);
    int errors=0, index=0;
    codec->thread_count=1;
    /* fftools/ffmpeg_dec.c applies the crop to each output frame, permitting
     * unaligned chroma offsets before it passes the planes downstream. */
    codec->apply_cropping=0;
    if (rc>=0)
        rc=avcodec_open2(codec,decoder,NULL);
    if (rc<0)
        fprintf(stderr,"E\topen\t0\t%d\n",rc);
    while (rc>=0 && (rc=av_read_frame(format,pkt))>=0) {
        if (pkt->stream_index==stream) {
            ++index;
            int status=avcodec_send_packet(codec,pkt);
            if (status<0) {
                ++errors;
                fprintf(stderr,"E\tsend\t%d\t%d\n",index,status);
            } else {
                status=drain(codec,frame);
                if (status!=AVERROR(EAGAIN)) {
                    ++errors;
                    fprintf(stderr,"E\treceive\t%d\t%d\n",index,status);
                }
            }
        }
        av_packet_unref(pkt);
    }
    if (rc==AVERROR_EOF) {
        rc=avcodec_send_packet(codec,NULL);
        if (rc>=0)
            rc=drain(codec,frame);
        if (rc!=AVERROR_EOF)
            fprintf(stderr,"E\tflush\t%d\t%d\n",index,rc);
    } else if (index) {
        fprintf(stderr,"E\tdemux\t%d\t%d\n",index,rc);
    }
    av_frame_free(&frame);
    av_packet_free(&pkt);
    avcodec_free_context(&codec);
    return rc==AVERROR_EOF && !errors?0:3;
}

/* Filter mode emits all output payloads, then the selected retained packets. */
int main(int argc, char **argv)
{
    int decode=argc==3 && !strcmp(argv[1],"--decode");
    if (argc!=2 && !decode)
        return 2;
    av_log_set_level(AV_LOG_QUIET);
    AVFormatContext *format=NULL;
    if (avformat_open_input(&format,argv[argc-1],NULL,NULL)<0)
        return 2;
    int stream=-1;
    for (unsigned i=0;i<format->nb_streams;++i)
        if (format->streams[i]->codecpar->codec_id==FILTER_CODEC) {
            stream=(int)i;
            break;
        }
    if (stream<0) {
        avformat_close_input(&format);
        return 2;
    }
    if (decode) {
        int rc=frames(format,stream);
        avformat_close_input(&format);
        return rc;
    }
    AVStream *st=format->streams[stream];
    AVBSFContext *ctx=NULL;
    if (av_bsf_alloc(av_bsf_get_by_name(FILTER_NAME),&ctx)<0 ||
        avcodec_parameters_copy(ctx->par_in,st->codecpar)<0)
        return 2;
    ctx->time_base_in=st->time_base;
    int rc=av_bsf_init(ctx);
    fprintf(stderr,"C\t%d\t%d\t%d\n",rc,ctx->par_in->extradata_size,ctx->par_out->extradata_size);
    if (rc<0)
        return 3;
    AVPacket *in=av_packet_alloc(), *out=av_packet_alloc(), *held[2]={0};
    int index=0, retained=0, held_index[2]={0};
    while ((rc=av_read_frame(format,in))>=0) {
        if (in->stream_index!=stream) {
            av_packet_unref(in);
            continue;
        }
        ++index;
        view('I',index,in);
        if (av_bsf_send_packet(ctx,in)<0)
            return 3;
        while ((rc=av_bsf_receive_packet(ctx,out))>=0) {
            size_t side;
            view('P',index,out);
            av_packet_get_side_data(out,AV_PKT_DATA_NEW_EXTRADATA,&side);
            if (retained<2 && (retained==0 || side)) {
                held_index[retained]=index;
                held[retained++]=av_packet_clone(out);
            }
            if (out->size)
                fwrite(out->data,1,out->size,stdout);
            av_packet_unref(out);
        }
        if (rc!=AVERROR(EAGAIN))
            fprintf(stderr,"R\t%d\t%d\n",index,rc);
    }
    fprintf(stderr,"E\t%d\n",rc);
    int ok=rc==AVERROR_EOF;
    if (ok) {
        av_bsf_send_packet(ctx,NULL);
        rc=av_bsf_receive_packet(ctx,out);
        fprintf(stderr,"B\t%d\n",rc);
        ok=rc==AVERROR_EOF;
    }
    av_packet_free(&out);
    av_packet_free(&in);
    av_bsf_free(&ctx);
    avformat_close_input(&format);
    for (int i=0;i<retained;++i) {
        view('H',held_index[i],held[i]);
        if (held[i]->size)
            fwrite(held[i]->data,1,held[i]->size,stdout);
        av_packet_free(&held[i]);
    }
    return ok?0:3;
}
