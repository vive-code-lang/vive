/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/avcodec.h"
#include "libavutil/imgutils.h"
#include "libavutil/opt.h"
#include "libavutil/stereo3d.h"
#include "libavutil/video_hint.h"
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <string.h>

enum Mode { REORDER, RECONFIGURE, NO_AQ, INTERLACED, BAD_SIZE, BAD_DENOM };
static int sent, refused, delivered, reconstructed;

static void bytes(const void *data, size_t n) { assert(fwrite(data,1,n,stdout)==n); }
static void word(int64_t n) { bytes(&n,sizeof(n)); }

static AVFrame *frame(int n, enum Mode mode)
{
    AVFrame *f = av_frame_alloc();
    f->format = AV_PIX_FMT_YUV420P;
    f->width = 96; f->height = 64;
    f->pts = 400 + 3*n;
    f->duration = 3;
    f->opaque = (void *)(uintptr_t)(n+1);
    f->opaque_ref = av_buffer_alloc(1);
    *f->opaque_ref->data = n;
    assert(!av_frame_get_buffer(f,0));
    for (size_t i = 0; i < f->buf[0]->size; i++)
        f->buf[0]->data[i] = n*67+i*3+(i>>2);
    if (n%4==0) f->pict_type = AV_PICTURE_TYPE_I;
    if (n%4==3) f->pict_type = AV_PICTURE_TYPE_P;
    if (mode == INTERLACED) f->flags |= AV_FRAME_FLAG_INTERLACED;
    int stride = sizeof(AVRegionOfInterest) + 4;
    AVFrameSideData *r = av_frame_new_side_data(f, AV_FRAME_DATA_REGIONS_OF_INTEREST, 2*stride);
    AVRegionOfInterest a = { .self_size = mode == BAD_SIZE ? 0 : stride, .left = 17, .top = 0,
                             .right = 62, .bottom = 27, .qoffset = {-2,5} };
    AVRegionOfInterest b = { .self_size = stride, .left = 1, .top = 15, .right = 96, .bottom = 64,
                             .qoffset = {1,mode == BAD_DENOM ? 0 : 2} };
    memcpy(r->data,&a,sizeof(a)); memcpy(r->data+stride,&b,sizeof(b));
    AVVideoHint *hint = av_video_hint_create_side_data(f,2);
    assert(hint);
    hint->type = n&1 ? AV_VIDEO_HINT_TYPE_CHANGED : AV_VIDEO_HINT_TYPE_CONSTANT;
    *av_video_hint_get_rect(hint,0) = (AVVideoRect){ 3,4,36,54 };
    *av_video_hint_get_rect(hint,1) = (AVVideoRect){ 32,0,64,32 };
    AVStereo3D *stereo = av_stereo3d_create_side_data(f);
    stereo->type = n%8;
    stereo->flags = n == 8 ? AV_STEREO3D_FLAG_INVERT : 0;
    AVFrameSideData *cc = av_frame_new_side_data(f,AV_FRAME_DATA_A53_CC,3);
    memcpy(cc->data,"\xfc\x80\x80",3);
    for (int i=0; i<2; i++) {
        AVFrameSideData *u = av_frame_new_side_data(f,AV_FRAME_DATA_SEI_UNREGISTERED,20);
        memset(u->data,0x17+n+i,20);
    }
    return f;
}

static void receive(AVCodecContext *c, AVPacket *p, AVFrame *pic)
{
    int rc;
    while (!(rc = avcodec_receive_packet(c,p))) {
        assert(p->opaque_ref && (uintptr_t)p->opaque == *p->opaque_ref->data + 1);
        word(p->pts); word(p->dts); word(p->duration); word(p->flags);
        word((uintptr_t)p->opaque); word(p->size); bytes(p->data,p->size);
        size_t len;
        assert(av_packet_get_side_data(p,AV_PKT_DATA_PRFT,&len));
        word(len);
        av_packet_unref(p);
        delivered++;
        assert(!avcodec_receive_frame(c,pic));
        uint8_t data[96*64*3];
        int size = av_image_copy_to_buffer(data,sizeof(data),(const uint8_t *const *)pic->data,pic->linesize,
                                           pic->format,pic->width,pic->height,1);
        assert(size > 0);
        word(pic->format); bytes(data,size);
        reconstructed++;
        av_frame_unref(pic);
    }
    assert(rc==AVERROR(EAGAIN) || rc==AVERROR_EOF);
    word(rc);
}

static void session(enum Mode mode)
{
    const AVCodec *codec = avcodec_find_encoder_by_name("libx264");
    assert(codec);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVPacket *p = av_packet_alloc();
    AVFrame *pic = av_frame_alloc();
    c->width = 96; c->height = 64;
    c->thread_count = 1;
    c->time_base = (AVRational){1,75};
    c->framerate = (AVRational){25,1};
    c->pix_fmt = AV_PIX_FMT_YUV420P;
    c->max_b_frames = 2;
    c->flags |= AV_CODEC_FLAG_COPY_OPAQUE | AV_CODEC_FLAG_FRAME_DURATION | AV_CODEC_FLAG_RECON_FRAME;
    c->export_side_data |= AV_CODEC_EXPORT_DATA_PRFT;
    assert(!av_opt_set(c->priv_data,"udu_sei","1",0));
    assert(!av_opt_set(c->priv_data,"mb_info","1",0));
    assert(!av_opt_set(c->priv_data,"aq-mode",mode==NO_AQ?"0":"1",0));
    assert(!avcodec_open2(c,codec,NULL));
    for (int i=0; i<=12; i++) {
        AVFrame *f = i < 12 ? frame(i,mode) : NULL;
        if (mode == RECONFIGURE) {
            c->sample_aspect_ratio = (AVRational){i+2,i+1};
            assert(!av_opt_set_double(c->priv_data,"crf",18+i,0));
        }
        int rc = avcodec_send_frame(c,f);
        word(rc);
        av_frame_free(&f);
        if (rc) {
            assert(rc==AVERROR(EINVAL) && (mode==BAD_SIZE || mode==BAD_DENOM));
            refused++;
            break;
        }
        sent += i < 12;
        receive(c,p,pic);
    }
    avcodec_free_context(&c);
    av_packet_free(&p);
    av_frame_free(&pic);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    for (int i=REORDER; i<=BAD_DENOM; i++) session(i);
    assert(sent==48 && refused==2 && delivered==48 && reconstructed==48);
    return 0;
}
