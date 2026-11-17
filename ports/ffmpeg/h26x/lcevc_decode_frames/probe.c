/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/avcodec_internal.h"
#include "libavcodec/decode.h"
#include "libavcodec/lcevcdec.h"
#include "libavutil/mem.h"

enum Fault { HEALTHY, FIRST_BUFFER, SECOND_BUFFER, HOLDER_REFUSED, FRAME_REFUSED };
static int fault, alloc_count, armed, open_refused, open_count;
void *lcdf_test_mallocz(size_t n);
AVFrame *lcdf_test_frame_alloc(void);
int lcdf_test_open(FFLCEVCContext **ctx, void *logctx);

void *lcdf_test_mallocz(size_t n)
{
    if (armed && fault == HOLDER_REFUSED) {
        armed = 0;
        return NULL;
    }
    return av_mallocz(n);
}

AVFrame *lcdf_test_frame_alloc(void)
{
    if (armed && fault == FRAME_REFUSED) {
        armed = 0;
        return NULL;
    }
    return av_frame_alloc();
}

int lcdf_test_open(FFLCEVCContext **ctx, void *logctx)
{
    ++open_count;
    return open_refused ? AVERROR(ENOMEM) : ff_lcevc_alloc(ctx, logctx);
}

static int buffers(AVCodecContext *ctx, AVFrame *f, int flags)
{
    ++alloc_count;
    printf(" buffer%d=%dx%d/%d/%d", alloc_count, f->width, f->height, f->format, flags);
    if ((alloc_count == 1 && fault == FIRST_BUFFER) || (alloc_count == 2 && fault == SECOND_BUFFER))
        return AVERROR(ENOSPC);
    int ret = av_frame_get_buffer(f, 32);
    if (alloc_count == 1)
        armed = 1;
    return ret;
}

static AVCodecContext *decoder(int exported, int strict)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    ctx->width = ctx->coded_width = 320;
    ctx->height = ctx->coded_height = 180;
    ctx->pix_fmt = AV_PIX_FMT_YUV420P;
    ctx->get_buffer2 = buffers;
    ctx->thread_count = 1;
    ctx->export_side_data = exported ? AV_CODEC_EXPORT_DATA_ENHANCEMENTS : 0;
    ctx->err_recognition = strict ? AV_EF_EXPLODE : 0;
    open_count = 0;
    int status = avcodec_open2(ctx, codec, NULL);
    printf("open export%d strict%d refuse%d = %d calls%d\n", exported, strict, open_refused, status, open_count);
    if (status < 0)
        avcodec_free_context(&ctx);
    return ctx;
}

static int frame(AVCodecContext *ctx, const uint8_t *payload, size_t size, enum Fault what)
{
    AVFrame *f = av_frame_alloc();
    f->format = ctx->pix_fmt;
    f->width = 320;
    f->height = 180;
    if (payload) {
        AVFrameSideData *sd = av_frame_new_side_data(f, AV_FRAME_DATA_LCEVC, size);
        if (!sd) abort();
        memcpy(sd->data, payload, size);
    }
    alloc_count = armed = 0;
    fault = what;
    printf("frame %d", what);
    int status = ff_get_buffer(ctx, f, AV_GET_BUFFER_FLAG_REF);
    FrameDecodeData *data = f->private_ref;
    FFLCEVCFrame *out = data && data->post_process ? data->post_process_opaque : NULL;
    printf(" => %d base=%dx%d post=%dx%d flags=%d/%d\n", status, f->width, f->height,
           out ? out->frame->width : 0, out ? out->frame->height : 0,
           out && data->post_process == ff_lcevc_process, out && data->post_process_opaque_free == ff_lcevc_unref);
    armed = fault = 0;
    av_frame_free(&f);
    return status;
}

int main(int argc, char **argv)
{
    static const uint8_t no_config[] = { 0, 0, 1, 0x78, 1, 0x26, 0xaa, 0x80 };
    static const uint8_t bad[] = { 0, 0, 1, 0x7a, 1, 0xff, 0xff, 0xff };
    if (argc != 2) return 1;
    setvbuf(stdout, NULL, _IONBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    FILE *file = fopen(argv[1], "rb");
    if (!file || fseek(file, 0, SEEK_END)) return 1;
    long n = ftell(file); rewind(file);
    uint8_t *payload = av_mallocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!payload || fread(payload, 1, n, file) != n || fclose(file)) return 1;
    for (int refusal = 0; refusal < 2; ++refusal)
        for (int strict = 0; strict < 2; ++strict)
            for (int exported = 0; exported < 2; ++exported) {
                open_refused = refusal;
                AVCodecContext *c = decoder(exported, strict);
                if (c && frame(c, payload, n, HEALTHY) < 0) return 2;
                avcodec_free_context(&c);
            }
    open_refused = 0;
    AVCodecContext *ctx = decoder(0, 1);
    if (!ctx) return 3;
    frame(ctx, NULL, 0, HEALTHY);
    frame(ctx, no_config, sizeof(no_config), HEALTHY);
    frame(ctx, bad, sizeof(bad), HEALTHY);
    for (int mode = FIRST_BUFFER; mode <= FRAME_REFUSED; ++mode) {
        if (frame(ctx, payload, n, mode) >= 0) return 4;
        if (frame(ctx, payload, n, HEALTHY) < 0) return 5;
    }
    frame(ctx, no_config, sizeof(no_config), HEALTHY);
    AVCodecContext *worker = decoder(0, 0);
    if (!worker) return 6;
    ff_decode_internal_sync(worker, ctx);
    frame(worker, no_config, sizeof(no_config), HEALTHY);
    avcodec_free_context(&worker);
    avcodec_free_context(&ctx);
    av_free(payload);
    return 0;
}
