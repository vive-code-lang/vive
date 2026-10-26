/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only libavcodec consumer. stdin contains the checked decoder-init
   bytes followed by length-prefixed access units. With track width/height
   arguments each access-unit length is followed by its leading and trailing sample trims.
   No container API is used. */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavutil/imgutils.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/samplefmt.h>

static int output_frame(const AVFrame *f)
{
    if (f->width) {
        int n = av_image_get_buffer_size(f->format,f->width,f->height,1);
        uint8_t *image = n > 0 ? av_malloc(n) : NULL;
        if (!image) return -1;
        int copied = av_image_copy_to_buffer(image,n,(const uint8_t *const *)f->data,
                                             f->linesize,f->format,f->width,f->height,1);
        int ok = copied == n && fwrite(image,1,n,stdout) == (size_t)n;
        av_free(image);
        return ok ? 0 : -1;
    }
    int width = av_get_bytes_per_sample(f->format), planar = av_sample_fmt_is_planar(f->format);
    int channels = f->ch_layout.nb_channels;
    if (width != 2 && width != 4) return -1;
    for (int i = 0; i < f->nb_samples; i++)
        for (int c = 0; c < channels; c++) {
            const uint8_t *p = f->extended_data[planar ? c : 0] +
                               (planar ? i : i * channels + c) * width;
            if (fwrite(p,1,width,stdout) != (size_t)width) return -1;
        }
    return 0;
}

static int decode(AVCodecContext *ctx, AVFrame *f, AVPacket *pkt)
{
    if (avcodec_send_packet(ctx,pkt) < 0) return -1;
    int rc;
    while ((rc=avcodec_receive_frame(ctx,f)) >= 0) {
        if (output_frame(f)) return -1;
        av_frame_unref(f);
    }
    return rc == AVERROR(EAGAIN) || rc == AVERROR_EOF ? 0 : -1;
}

int main(int argc, char **argv)
{
    if (argc != 2 && argc != 4) return 2;
    const AVCodec *codec = avcodec_find_decoder_by_name(argv[1]);
    AVCodecContext *ctx = codec ? avcodec_alloc_context3(codec) : NULL;
    AVPacket *pkt = av_packet_alloc();
    AVFrame *frame = av_frame_alloc();
    uint8_t size[4];
    int result = 1;
    if (!ctx || !pkt || !frame || fread(size,1,4,stdin)!=4) goto done;
    uint32_t extra = AV_RL32(size);
    if (extra > INT_MAX-AV_INPUT_BUFFER_PADDING_SIZE) goto done;
    ctx->extradata = av_mallocz((size_t)extra+AV_INPUT_BUFFER_PADDING_SIZE);
    if (!ctx->extradata || fread(ctx->extradata,1,extra,stdin)!=extra) goto done;
    ctx->extradata_size = (int)extra;
    if (argc==4) { ctx->width=atoi(argv[2]); ctx->height=atoi(argv[3]); }
    ctx->thread_count = 1;
    if (avcodec_open2(ctx,codec,NULL)<0) goto done;
    for (;;) {
        size_t n = fread(size,1,4,stdin);
        if (!n && feof(stdin)) break;
        if (n!=4) goto done;
        uint32_t bytes = AV_RL32(size);
        uint32_t skip=0, discard=0;
        if (argc==4) {
            if (fread(size,1,4,stdin)!=4) goto done;
            skip=AV_RL32(size);
            if (fread(size,1,4,stdin)!=4) goto done;
            discard=AV_RL32(size);
        }
        if (bytes>INT_MAX || av_new_packet(pkt,(int)bytes)<0 ||
            fread(pkt->data,1,bytes,stdin)!=bytes) goto done;
        if (skip || discard) {
            uint8_t *side=av_packet_new_side_data(pkt,AV_PKT_DATA_SKIP_SAMPLES,10);
            if (!side) goto done;
            memset(side,0,10);
            AV_WL32(side,skip);
            AV_WL32(side+4,discard);
        }
        if (decode(ctx,frame,pkt)) goto done;
        av_packet_unref(pkt);
    }
    result = decode(ctx,frame,NULL)!=0 || fflush(stdout)!=0;
done:
    av_frame_free(&frame); av_packet_free(&pkt); avcodec_free_context(&ctx);
    return result;
}
