/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/decode.h"
#include "libavcodec/lcevcdec.h"
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

__typeof__(LCEVC_CreateDecoder) probe_create;
__typeof__(LCEVC_InitializeDecoder) probe_init;
__typeof__(LCEVC_DefaultPictureDesc) probe_desc;
__typeof__(LCEVC_AllocPictureExternal) probe_picture;
__typeof__(av_frame_clone) probe_clone;
__typeof__(LCEVC_SetPictureUserData) probe_user_data;
__typeof__(LCEVC_SendDecoderBase) probe_base;
__typeof__(LCEVC_SendDecoderPicture) probe_send;
__typeof__(LCEVC_ReceiveDecoderPicture) probe_receive;
__typeof__(LCEVC_GetPictureDesc) probe_result_desc;
__typeof__(LCEVC_FreePicture) probe_free;
__typeof__(LCEVC_ReceiveDecoderBase) probe_receive_base;
__typeof__(LCEVC_SynchronizeDecoder) probe_synchronize;

static const char *fault;
static unsigned injected, described, allocated, synchronized;

static int checkpoint(const char *name)
{
    printf(" %s", name);
    if (strcmp(name, fault))
        return 0;
    injected++;
    return 1;
}

LCEVC_ReturnCode probe_create(LCEVC_DecoderHandle *h, LCEVC_AccelContextHandle accel)
{
    return checkpoint("create") ? LCEVC_Error : LCEVC_CreateDecoder(h, accel);
}

LCEVC_ReturnCode probe_init(LCEVC_DecoderHandle h)
{
    return checkpoint("init") ? LCEVC_Error : LCEVC_InitializeDecoder(h);
}

LCEVC_ReturnCode probe_desc(LCEVC_PictureDesc *out, LCEVC_ColorFormat fmt, uint32_t width, uint32_t height)
{
    printf(" %u/%u/%u", (unsigned)fmt, width, height);
    return checkpoint(described++ ? "output-desc" : "base-desc") ? LCEVC_Error :
           LCEVC_DefaultPictureDesc(out, fmt, width, height);
}

LCEVC_ReturnCode probe_picture(LCEVC_DecoderHandle h, const LCEVC_PictureDesc *desc,
                              const LCEVC_PictureBufferDesc *buf, const LCEVC_PicturePlaneDesc *planes,
                              LCEVC_PictureHandle *out)
{
    return checkpoint(allocated++ ? "output-picture" : "base-picture") ? LCEVC_Error :
           LCEVC_AllocPictureExternal(h, desc, buf, planes, out);
}

AVFrame *probe_clone(const AVFrame *f)
{
    return checkpoint("clone") ? NULL : av_frame_clone(f);
}

LCEVC_ReturnCode probe_user_data(LCEVC_DecoderHandle h, LCEVC_PictureHandle p, void *data)
{
    return checkpoint("user-data") ? LCEVC_Error : LCEVC_SetPictureUserData(h, p, data);
}

LCEVC_ReturnCode probe_base(LCEVC_DecoderHandle h, uint64_t ts, LCEVC_PictureHandle p,
                           uint32_t timeout, void *data)
{
    return checkpoint("base") ? LCEVC_Error : LCEVC_SendDecoderBase(h, ts, p, timeout, data);
}

LCEVC_ReturnCode probe_send(LCEVC_DecoderHandle h, LCEVC_PictureHandle p)
{
    if (!strcmp(fault, "pending")) {
        injected++;
        return LCEVC_Error;
    }
    return checkpoint("output") ? LCEVC_Error : LCEVC_SendDecoderPicture(h, p);
}

LCEVC_ReturnCode probe_receive_base(LCEVC_DecoderHandle h, LCEVC_PictureHandle *p)
{
    if (!strcmp(fault, "pending") && !synchronized)
        return LCEVC_Again;
    return LCEVC_ReceiveDecoderBase(h, p);
}

LCEVC_ReturnCode probe_synchronize(LCEVC_DecoderHandle h, bool drop)
{
    LCEVC_ReturnCode ret = LCEVC_SynchronizeDecoder(h, drop);
    synchronized = ret == LCEVC_Success;
    return ret;
}

LCEVC_ReturnCode probe_receive(LCEVC_DecoderHandle h, LCEVC_PictureHandle *p, LCEVC_DecodeInformation *i)
{
    return checkpoint("receive") ? LCEVC_Error : LCEVC_ReceiveDecoderPicture(h, p, i);
}

LCEVC_ReturnCode probe_result_desc(LCEVC_DecoderHandle h, LCEVC_PictureHandle p, LCEVC_PictureDesc *d)
{
    return checkpoint("result-desc") ? LCEVC_Error : LCEVC_GetPictureDesc(h, p, d);
}

LCEVC_ReturnCode probe_free(LCEVC_DecoderHandle h, LCEVC_PictureHandle p)
{
    printf(" free");
    return LCEVC_FreePicture(h, p);
}

static int base_frame(const char *file, AVFrame *base)
{
    AVFormatContext *fmt = NULL;
    AVCodecContext *avctx;
    AVPacket *pkt = av_packet_alloc();
    const AVCodec *codec;
    if (avformat_open_input(&fmt, file, NULL, NULL) < 0 || avformat_find_stream_info(fmt, NULL) < 0)
        return -1;
    int v = av_find_best_stream(fmt, AVMEDIA_TYPE_VIDEO, -1, -1, &codec, 0);
    if (v < 0 || !(avctx = avcodec_alloc_context3(codec)))
        return -1;
    avcodec_parameters_to_context(avctx, fmt->streams[v]->codecpar);
    avctx->export_side_data |= AV_CODEC_EXPORT_DATA_ENHANCEMENTS;
    avctx->thread_count = 1;
    if (avcodec_open2(avctx, codec, NULL) < 0)
        return -1;
    int got = 0;
    while (!got && av_read_frame(fmt, pkt) >= 0) {
        if (pkt->stream_index == v && !avcodec_send_packet(avctx, pkt))
            got = !avcodec_receive_frame(avctx, base);
        av_packet_unref(pkt);
    }
    av_packet_free(&pkt);
    avcodec_free_context(&avctx);
    avformat_close_input(&fmt);
    return got ? 0 : -1;
}

static int picture(const char *file)
{
    AVFrame *base = av_frame_alloc();
    FFLCEVCContext *ctx = NULL;
    FFLCEVCFrame *fc = av_mallocz(sizeof(*fc));
    FrameDecodeData *decode = av_refstruct_allocz(sizeof(*decode));
    int width = 0, height = 0;
    if (base_frame(file, base) < 0 || !av_frame_get_side_data(base, AV_FRAME_DATA_LCEVC) ||
        ff_lcevc_alloc(&ctx, NULL) < 0 || ff_lcevc_parse_frame(ctx, base, &width, &height, NULL) < 0 ||
        width <= base->width || height <= base->height)
        return 1;
    fc->lcevc = av_refstruct_ref(ctx);
    fc->frame = av_frame_alloc();
    fc->frame->format = base->format;
    fc->frame->width = width;
    fc->frame->height = height;
    if (av_frame_get_buffer(fc->frame, 0) < 0)
        return 1;
    decode->post_process_opaque = fc;
    av_refstruct_unref(&base->private_ref);
    base->private_ref = decode;
    AVBufferRef *watch = av_buffer_ref(base->buf[0]);
    if (!strcmp(fault, "no-side"))
        av_frame_remove_side_data(base, AV_FRAME_DATA_LCEVC);
    int ret = ff_lcevc_process(NULL, base);
    printf(" result %d initialized %d size %d %d side %d pts %"PRId64" refs %d\n", ret, ctx->initialized,
           base->width, base->height, !!av_frame_get_side_data(base, AV_FRAME_DATA_LCEVC),
           base->pts, av_buffer_get_ref_count(watch));
    ff_lcevc_unref(fc);
    av_refstruct_unref(&ctx);
    av_frame_free(&base);
    printf("released refs %d injected %u\n", av_buffer_get_ref_count(watch), injected);
    av_buffer_unref(&watch);
    return strcmp(fault, "none") && strcmp(fault, "no-side") && injected != 1;
}

static int parse(void)
{
    FFLCEVCContext *c = NULL;
    AVFrame *frame = av_frame_alloc();
    for (int limit = 1; limit <= 2048; limit *= 2) {
        av_max_alloc(limit);
        int ret = ff_lcevc_alloc(&c, NULL);
        av_max_alloc(INT_MAX);
        printf("alloc %d %d %d\n", limit, ret, !!c);
        av_refstruct_unref(&c);
    }
    if (ff_lcevc_alloc(&c, NULL) < 0)
        return 1;
    uint8_t hdr[4];
    while (fread(hdr, 1, 4, stdin) == 4) {
        unsigned n = AV_RB32(hdr);
        AVBufferRef *buf = av_buffer_allocz(n + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!buf || fread(buf->data, 1, n, stdin) != n)
            return 1;
        AVFrameSideData *s = av_frame_new_side_data_from_buf(frame, AV_FRAME_DATA_LCEVC, buf);
        s->size = n;
        int w = 1337, h = 2047;
        int ret = ff_lcevc_parse_frame(c, frame, &w, &h, NULL);
        printf("parse %d %d %d %d\n", ret, w, h, av_buffer_get_ref_count(buf));
        av_frame_unref(frame);
    }
    av_refstruct_unref(&c);
    av_frame_free(&frame);
    return ferror(stdin) || ferror(stdout);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    fault = argv[1];
    return !strcmp(fault, "parse") ? parse() : picture(argv[2]);
}
