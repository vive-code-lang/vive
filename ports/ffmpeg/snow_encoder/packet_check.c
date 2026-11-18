/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"

static void word(int64_t v) { fwrite(&v,sizeof(v),1,stdout); }
static void bytes(const void *v, size_t n) { word(n); if (n) fwrite(v,1,n,stdout); }
static void fill(AVFrame *f, int t)
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f->format);
    for (int p = 0; p < d->nb_components; p++) {
        int w = AV_CEIL_RSHIFT(f->width, p ? d->log2_chroma_w : 0);
        int h = AV_CEIL_RSHIFT(f->height, p ? d->log2_chroma_h : 0);
        for (int y = 0; y < h; y++) for (int x = 0; x < w; x++)
            f->data[p][y*f->linesize[p]+x] = (x-3*t)*5 ^ (y+t)*7 ^ ((x/11+y/7+t/3)&1)*81 ^ 19*p;
    }
}
static int reconstructed(AVCodecContext *c, AVFrame *f)
{
    int ret = avcodec_receive_frame(c,f); word(ret);
    if (ret < 0) return ret;
    int n = av_image_get_buffer_size(f->format,f->width,f->height,1);
    uint8_t *out = av_malloc(n);
    if (!out) return AVERROR(ENOMEM);
    ret = av_image_copy_to_buffer(out,n,(const uint8_t *const *)f->data,f->linesize,f->format,f->width,f->height,1);
    if (ret >= 0) { word(f->pts); word(f->pict_type); word(f->quality); word(f->flags); bytes(out,n); }
    av_free(out); av_frame_unref(f); return ret < 0 ? ret : 0;
}
int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    const int mode=atoi(argv[1]), pred=atoi(argv[3]), search=atoi(argv[4]), portable=atoi(argv[5]), q=atoi(argv[6]);
    if (portable) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    const AVCodec *codec=avcodec_find_encoder(AV_CODEC_ID_SNOW);
    AVCodecContext *c=avcodec_alloc_context3(codec);
    AVFrame *src=av_frame_alloc(), *ref=av_frame_alloc(); AVPacket *pkt=av_packet_alloc();
    if (!c || !src || !ref || !pkt) return 2;
    c->width=search==3?96:100; c->height=search==3?64:68; c->pix_fmt=av_get_pix_fmt(argv[2]); c->time_base=(AVRational){1,25};
    c->thread_count=1; c->strict_std_compliance=FF_COMPLIANCE_EXPERIMENTAL;
    c->flags |= AV_CODEC_FLAG_BITEXACT | AV_CODEC_FLAG_RECON_FRAME | AV_CODEC_FLAG_PSNR;
    if (mode != 3) c->flags |= AV_CODEC_FLAG_QSCALE;
    else { c->bit_rate=220000; c->flags |= AV_CODEC_FLAG_PASS1; }
    if (mode & 1) c->flags |= AV_CODEC_FLAG_4MV | AV_CODEC_FLAG_QPEL;
    c->global_quality=q*FF_QP2LAMBDA; c->refs=3; c->gop_size=5;
    av_opt_set_int(c->priv_data,"pred",pred,0); av_opt_set_int(c->priv_data,"motion_est",search,0);
    av_opt_set_int(c->priv_data,"memc_only",mode==1,0); av_opt_set_int(c->priv_data,"no_bitstream",mode==2,0);
    av_opt_set_int(c->priv_data,"sc_threshold",mode==4?-100000000:100000000,0);
    int ret=avcodec_open2(c,codec,NULL); word(ret); if (ret<0) return 2;
    src->format=c->pix_fmt; src->width=c->width; src->height=c->height;
    if (av_frame_get_buffer(src,32)<0) return 2;
    unsigned count=0, recons=0; size_t coded=0;
    for (int t=0;t<=10;t++) {
        if (t<10) { if (av_frame_make_writable(src)<0) return 2; fill(src,t); src->pts=3*t+1; src->quality=c->global_quality; }
        ret=avcodec_send_frame(c,t==10?NULL:src); word(ret); if (ret<0) return 2;
        for (;;) {
            ret=avcodec_receive_packet(c,pkt); word(ret);
            if (ret==AVERROR_EOF || ret==AVERROR(EAGAIN)) break;
            if (ret<0) return 2;
            word(pkt->pts); word(pkt->dts); word(pkt->flags); bytes(pkt->data,pkt->size);
            word(pkt->side_data_elems); for (int i=0;i<pkt->side_data_elems;i++) {
                word(pkt->side_data[i].type); bytes(pkt->side_data[i].data,pkt->side_data[i].size);
            }
            for (int i=0;i<4;i++) word(c->error[i]);
            if (c->stats_out) bytes(c->stats_out,strlen(c->stats_out)); else bytes(NULL,0);
            coded+=pkt->size; count++; if (reconstructed(c,ref)<0) return 2;
            recons++; av_packet_unref(pkt);
        }
    }
    fprintf(stderr,"%u %u %zu\n",count,recons,coded);
    avcodec_free_context(&c); av_frame_free(&src); av_frame_free(&ref); av_packet_free(&pkt);
    return count==10 && recons==count ? 0 : 1;
}
