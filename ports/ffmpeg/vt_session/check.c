/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Observe private callback, decoded-buffer and public allocation outcomes.
 * The native and checked copies of the pinned C TU are linked separately. */
#include <stdio.h>
#include <string.h>
#include "libavcodec/videotoolbox.c"

static AVCodecContext codec;
static AVCodecInternal internals;
static VTContext state;

static CVPixelBufferRef sample(unsigned format, int w, int h)
{
    CVPixelBufferRef pixel = NULL;
    if (CVPixelBufferCreate(NULL, w, h, format, NULL, &pixel)) return NULL;
    return pixel;
}

static int callbacks(void)
{
    static const int statuses[] = {0, -17694, -12909, -12903, -12911, 12};
    const CMTime zero = CMTimeMake(0, 1);
    CVPixelBufferRef pixel = sample(kCVPixelFormatType_32BGRA, 32, 32);
    if (!pixel) return 1;
    for (unsigned seed=0; seed < 128; ++seed) {
        state.reconfig_needed = seed & 1;
        for (unsigned j=0;j<16;j++) {
            int index = (j * 7 + seed) % FF_ARRAY_ELEMS(statuses);
            CVPixelBufferRef send = ((j + seed) % 5 == 0) ? pixel : NULL;
            videotoolbox_decoder_callback(&state, NULL, statuses[index], 0, send, zero, zero);
            printf("cb %u %u %d %d %d\n",seed,j,state.reconfig_needed,!!state.frame,state.frame==pixel);
        }
    }
    if (state.frame) CVPixelBufferRelease(state.frame);
    state.frame = NULL;
    CVPixelBufferRelease(pixel);
    return 0;
}

static int pictures(AVBufferRef *device)
{
    static const enum AVPixelFormat formats[] = {AV_PIX_FMT_BGRA, AV_PIX_FMT_NV12, AV_PIX_FMT_YUV420P};
    for (unsigned i=0;i<128;i++) {
        AVFrame *f = av_frame_alloc();
        int w = 32 + (i % 3) * 16, h = 48;
        CVPixelBufferRef pixel = sample(kCVPixelFormatType_32BGRA,w,h);
        if (!f || !pixel) return 1;
        codec.width = w; codec.height = h;
        codec.pix_fmt = AV_PIX_FMT_VIDEOTOOLBOX;
        codec.color_range = AVCOL_RANGE_JPEG;
        if (i & 1) {
            AVBufferRef *ref = av_hwframe_ctx_alloc(device);
            if (!ref) return 1;
            AVHWFramesContext *c = (AVHWFramesContext*)ref->data;
            c->format = AV_PIX_FMT_VIDEOTOOLBOX;
            c->sw_format = formats[(i>>3)%3];
            c->width = w + (int)((i>>1)&1) * 16;
            c->height = h;
            if (av_hwframe_ctx_init(ref)<0) return 1;
            state.cached_hw_frames_ctx = ref;
        }
        state.frame = CVPixelBufferRetain(pixel);
        int allocated = ff_videotoolbox_alloc_frame(&codec,f);
        if (allocated < 0) return 1;
        if (i % 13 == 0) { av_buffer_unref(&f->buf[0]); }
        if (i % 11 == 0) f->data[3] = (uint8_t *)pixel;
        if (i % 19 == 0) av_max_alloc(1);
        int adopted = videotoolbox_buffer_create(&codec,f);
        av_max_alloc(INT_MAX);
        int displayed = INT_MAX;
        if (adopted == 0) {
            f->crop_left = f->crop_right = f->crop_bottom = f->crop_top = 3;
            displayed = videotoolbox_postproc_frame(&codec,f);
        }
        printf("pic %u %d %d %d %d %d %d %d %d %d %zu",i,allocated,adopted,displayed,
               !!state.frame,!!f->buf[0],!!f->hw_frames_ctx,(CVPixelBufferRef)f->data[3]==pixel,
               f->width,f->height,f->crop_left);
        if (state.cached_hw_frames_ctx) {
            AVHWFramesContext *c = (AVHWFramesContext*)state.cached_hw_frames_ctx->data;
            printf(" cache %d %d %d",c->sw_format,c->width,c->height);
        }
        putchar('\n');
        av_frame_free(&f);
        av_buffer_unref(&state.cached_hw_frames_ctx);
        if (state.frame) CVPixelBufferRelease(state.frame);
        state.frame = NULL;
        CVPixelBufferRelease(pixel);
    }
    return 0;
}

int main(void)
{
    AVBufferRef *device = NULL;
    av_log_set_level(AV_LOG_QUIET);
    codec.internal = &internals;
    internals.hwaccel_priv_data = &state;
    state.logctx = &codec;
    if (callbacks()) return 1;
    if (av_hwdevice_ctx_create(&device,AV_HWDEVICE_TYPE_VIDEOTOOLBOX,NULL,NULL,0)<0) return 1;
    int rc = pictures(device);
    av_buffer_unref(&device);
    return rc || ferror(stdout);
}
