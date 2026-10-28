/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static int acquired, released, fail_alloc;
static void release_ref(void *opaque, uint8_t *data)
{
    AVBufferRef *inner = opaque;
    av_buffer_unref(&inner);
    released++;
}

static int watch(AVBufferRef **ref)
{
    AVBufferRef *owner = *ref;
    AVBufferRef *observed = av_buffer_create(owner->data, owner->size, release_ref, owner, 0);
    if (!observed) return AVERROR(ENOMEM);
    *ref = observed;
    acquired++;
    return 0;
}

static int get_frame(AVCodecContext *ctx, AVFrame *f, int flags)
{
    if (fail_alloc) return AVERROR(ENOMEM);
    int ret = avcodec_default_get_buffer2(ctx, f, flags);
    for (int i = 0; ret >= 0 && i < AV_NUM_DATA_POINTERS && f->buf[i]; i++)
        ret = watch(&f->buf[i]);
    for (int i = 0; ret >= 0 && i < f->nb_extended_buf; i++)
        ret = watch(&f->extended_buf[i]);
    return ret;
}

static int get_packet(AVCodecContext *ctx, AVPacket *p, int flags)
{
    if (fail_alloc) return AVERROR(ENOMEM);
    int ret = avcodec_default_get_encode_buffer(ctx, p, flags);
    return ret < 0 ? ret : watch(&p->buf);
}

static void fill(uint8_t *data, int n, int seed)
{
    for (int i=0; i<n; i++) data[i]=(i*73 + seed*47 + 11) & 255;
}

static void frame_data(AVFrame *f, int read, int seed)
{
    int n = f->ch_layout.nb_channels;
    int planes = av_sample_fmt_is_planar(f->format) ? n : 1;
    int bytes = f->nb_samples * av_get_bytes_per_sample(f->format) * (n/planes);
    for (int i=0; i<planes; i++) {
        if (read) fwrite(f->extended_data[i], 1, bytes, stdout);
        else fill(f->extended_data[i], bytes, seed+i);
    }
}

int main(int argc, char **argv)
{
    if (argc!=7) return 2;
    int enc=!strcmp(argv[1],"encode"), ch=atoi(argv[3]), rate=atoi(argv[4]);
    int tail=atoi(argv[5]);
    fail_alloc=atoi(argv[6]);
    const AVCodec *codec=enc ? avcodec_find_encoder_by_name(argv[2]) : avcodec_find_decoder_by_name(argv[2]);
    AVCodecContext *c=avcodec_alloc_context3(codec);
    AVFrame *f=av_frame_alloc(), *saved_frame=av_frame_alloc();
    AVPacket *p=av_packet_alloc(), *saved_packet=av_packet_alloc();
    if (!codec || !c || !f || !p || !saved_frame || !saved_packet) return 2;
    av_log_set_level(AV_LOG_QUIET);
    av_channel_layout_default(&c->ch_layout,ch);
    c->sample_rate=rate; c->time_base=(AVRational){1,rate}; c->thread_count=1;
    const void *fmts;
    if (enc) {
        if (avcodec_get_supported_config(c,codec,AV_CODEC_CONFIG_SAMPLE_FORMAT,0,&fmts,NULL)<0) return 2;
        c->sample_fmt=*(const enum AVSampleFormat *)fmts;
        c->get_encode_buffer=get_packet;
    } else c->get_buffer2=get_frame;
    if (avcodec_open2(c,codec,NULL)<0) return 2;
    fprintf(stderr,"open %d %d %d %"PRId64" %d %d\n",c->sample_fmt,c->bits_per_coded_sample,c->block_align,c->bit_rate,c->frame_size,c->bits_per_raw_sample);
    int saved=0;
    for (int i=0; i<2; i++) {
        int samples=i ? 7 : 257, sent, got;
        if (enc) {
            f->format=c->sample_fmt; f->sample_rate=rate; f->nb_samples=samples; f->pts=73+i*257;
            if (av_channel_layout_copy(&f->ch_layout,&c->ch_layout)<0 || av_frame_get_buffer(f,0)<0) return 2;
            frame_data(f,0,5+i);
            sent=avcodec_send_frame(c,f); av_frame_unref(f);
            got=avcodec_receive_packet(c,p);
        } else {
            int bytes=samples*ch*(av_get_bits_per_sample(codec->id)/8)+(i ? tail : 0);
            if (av_new_packet(p,bytes)<0) return 2;
            fill(p->data,bytes,5+i); p->pts=73+i*257;
            sent=avcodec_send_packet(c,p); av_packet_unref(p);
            got=avcodec_receive_frame(c,f);
        }
        fprintf(stderr,"frame %d %d %d %d %"PRId64" %"PRId64" %d %d\n",i,sent,got,enc?p->size:f->nb_samples,
                enc?p->pts:f->pts,enc?p->duration:f->duration,acquired,released);
        if (got==0) {
            if (enc) {
                fwrite(p->data,1,p->size,stdout);
                if (!i && av_packet_ref(saved_packet,p)<0) return 2;
            } else {
                frame_data(f,1,0);
                if (!i && av_frame_ref(saved_frame,f)<0) return 2;
            }
            if (!i) saved=1;
        }
        av_frame_unref(f); av_packet_unref(p);
        if (fail_alloc) break;
    }
    avcodec_free_context(&c);
    fprintf(stderr,"closed %d %d\n",acquired,released);
    if (saved) {
        if (enc) fwrite(saved_packet->data,1,saved_packet->size,stdout);
        else frame_data(saved_frame,1,0);
    }
    av_frame_free(&saved_frame); av_packet_free(&saved_packet);
    fprintf(stderr,"released %d %d\n",acquired,released);
    av_packet_free(&p); av_frame_free(&f);
    return acquired!=released;
}
