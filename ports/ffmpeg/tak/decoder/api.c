/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavcodec/codec_internal.h"
#include "libavcodec/takdsp.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include <limits.h>
#include <stdalign.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int refuse, requests, allocations, releases, created;
void tak_test_fast_malloc(void *p, unsigned *capacity, size_t bytes)
{
    int fail = refuse == 5 && ++allocations == 1;
    if (fail) av_max_alloc(1);
    av_fast_malloc(p, capacity, bytes);
    if (fail) av_max_alloc(INT_MAX);
}
static void free_plane(void *unused, uint8_t *p) { releases++; av_free(p); }
static int get_buffer(AVCodecContext *av, AVFrame *f, int flags)
{
    requests++;
    if (refuse == 1 && requests == 1) return AVERROR(ENOMEM);
    size_t n = (size_t)f->nb_samples * av_get_bytes_per_sample(f->format);
    f->linesize[0] = n;
    for (int ch = 0; ch < f->ch_layout.nb_channels; ch++) {
        /* Upstream x86 DSP stores whole aligned vectors into ordinary FFmpeg planes. */
        size_t bytes = refuse == 3 && ch + 1 == f->ch_layout.nb_channels ? n-1 : n+64;
        uint8_t *p = av_malloc(bytes);
        if (!p) return AVERROR(ENOMEM);
        memset(p, 0x56, bytes);
        f->buf[ch] = av_buffer_create(p, bytes, free_plane, NULL, 0);
        if (!f->buf[ch]) { av_free(p); return AVERROR(ENOMEM); }
        created++;
        f->data[ch] = p;
        if (refuse == 2 && requests == 1) return AVERROR(ENOMEM);
    }
    f->extended_data = f->data;
    return 0;
}
static void record_frame(AVFrame *f)
{
    fprintf(stderr, "FRAME %d %d %d %d\n", f->nb_samples, f->sample_rate, f->ch_layout.nb_channels, f->format);
    int w = av_get_bytes_per_sample(f->format);
    for (int i=0; i<f->nb_samples; i++)
        for (int j=0; j<f->ch_layout.nb_channels; j++)
            fwrite(f->extended_data[j] + (size_t)i*w, w, 1, stdout);
}
static int dsp(void)
{
    TAKDSPContext ops;
    ff_takdsp_init(&ops);
    uint32_t seed = 19;
    for (int mode = 1; mode <= 4; mode++)
        for (int n=0; n<=513; n++) {
            alignas(64) int32_t x[513+16]={0}, y[513+16]={0};
            for (int i=0; i<n; i++) {
                seed = seed * 1664525u + 1013904223u; x[i]=seed;
                seed = seed * 1664525u + 1013904223u; y[i]=seed;
            }
            if (mode==1) ops.decorrelate_ls(x,y,n);
            if (mode==2) ops.decorrelate_sr(x,y,n);
            if (mode==3) ops.decorrelate_sm(x,y,n);
            if (mode==4) ops.decorrelate_sf(x,y,n,n%17,(n%1024)-512);
            fwrite(x,sizeof(*x),n,stdout); fwrite(y,sizeof(*y),n,stdout);
        }
    return ferror(stdout);
}
int main(int argc,char **argv)
{
    if (argc == 2 && !strcmp(argv[1],"dsp")) return dsp();
    if (argc != 5) return 2;
    int direct = !strcmp(argv[1],"direct"), depth = atoi(argv[2]), flags = atoi(argv[3]);
    refuse = atoi(argv[4]);
    av_log_set_level(AV_LOG_DEBUG);
    const AVCodec *codec=avcodec_find_decoder(AV_CODEC_ID_TAK);
    AVCodecContext *av=avcodec_alloc_context3(codec);
    AVFrame *f=av_frame_alloc(), *saved=av_frame_alloc();
    AVPacket *p=av_packet_alloc();
    av->bits_per_coded_sample=depth;
    av->sample_rate=44100;
    av->thread_count=1;
    av->get_buffer2=get_buffer;
    av->err_recognition = flags;
    int rc=avcodec_open2(av,codec,NULL);
    fprintf(stderr,"OPEN %d %d %d\n",rc,av->bits_per_raw_sample,av->sample_fmt);
    uint8_t word[4];
    if (rc >= 0) while(fread(word,1,4,stdin)==4) {
        size_t n=AV_RB32(word);
        if (av_new_packet(p,n)<0 || fread(p->data,1,n,stdin)!=n) return 2;
        if (refuse==4) p->size = n + AV_INPUT_BUFFER_PADDING_SIZE + 1;
        int got=0;
        if (direct) rc=ffcodec(codec)->cb.decode(av,f,&got,p);
        else {
            rc=avcodec_send_packet(av,p);
            fprintf(stderr,"SEND %d\n",rc);
            if (rc>=0) { rc=avcodec_receive_frame(av,f); got=!rc; }
        }
        fprintf(stderr,"CALL %d %d %d %d %d\n",rc,got,!!f->buf[0],f->nb_samples,requests);
        if (got) {
            record_frame(f);
            if (!saved->buf[0] && av_frame_ref(saved,f)<0) return 2;
        }
        av_frame_unref(f);
        av_packet_unref(p);
    }
    avcodec_free_context(&av);
    fprintf(stderr,"CLOSE %d %d\n",created,releases);
    if (saved->buf[0]) record_frame(saved);
    av_frame_free(&saved); av_frame_free(&f); av_packet_free(&p);
    fprintf(stderr,"RELEASE %d %d\n",created,releases);
    return created!=releases || ferror(stdout);
}
