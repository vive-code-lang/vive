/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Exercise the registered CUDA parser callbacks and their private FFmpeg queue
 * against deterministic SDK refusals. The companion runner compares both builds.
 */
#include "libavcodec/cuviddec.c"
#include <stdio.h>

static unsigned history, calls;
static void word(uint64_t x) { if (fwrite(&x, sizeof(x), 1, stdout) != 1) abort(); }
static CUresult reply(unsigned service) { word(service); return (history * 17 + service + calls++) % 23 ? CUDA_SUCCESS : (CUresult)1; }
static CUresult CUDAAPI error_name(CUresult e, const char **name) { *name = "injected"; return CUDA_SUCCESS; }
static CUresult CUDAAPI push(CUcontext c) { word((uintptr_t)c); return reply(1); }
static CUresult CUDAAPI pop(CUcontext *old) { *old = NULL; return reply(2); }
static CUresult CUDAAPI parse_packet(CUvideoparser p, CUVIDSOURCEDATAPACKET *packet)
{
    word(packet->flags); word(packet->timestamp); word(packet->payload_size);
    if (packet->payload_size) word(packet->payload[packet->payload_size - 1]);
    return reply(3);
}
static CUresult CUDAAPI parse_create(CUvideoparser *p, CUVIDPARSERPARAMS *params)
{
    CUresult r = reply(4);
    if (r == CUDA_SUCCESS) *p = (CUvideoparser)(uintptr_t)3;
    return r;
}
static CUresult CUDAAPI parse_destroy(CUvideoparser p) { return reply(5); }
static CUresult CUDAAPI decode_picture(CUvideodecoder d, CUVIDPICPARAMS *pic)
{
    word(pic->CurrPicIdx); word(pic->intra_pic_flag); return reply(6);
}
static CUresult CUDAAPI decode_destroy(CUvideodecoder d) { return reply(7); }
static CUresult CUDAAPI get_caps(CUVIDDECODECAPS *caps)
{
    word(caps->eCodecType); word(caps->eChromaFormat); word(caps->nBitDepthMinus8);
    caps->bIsSupported = (history + caps->nBitDepthMinus8) % 7 != 0;
    caps->nMinWidth = caps->nMinHeight = 48; caps->nMaxWidth = 4096; caps->nMaxHeight = 2160; caps->nMaxMBCount = 16384;
    return reply(8);
}

int main(void)
{
    CudaFunctions cuda = { .cuCtxPushCurrent = push, .cuCtxPopCurrent = pop, .cuGetErrorName = error_name, .cuGetErrorString = error_name };
    CuvidFunctions decoder = { .cuvidParseVideoData = parse_packet, .cuvidCreateVideoParser = parse_create,
        .cuvidDestroyVideoParser = parse_destroy, .cuvidDecodePicture = decode_picture, .cuvidDestroyDecoder = decode_destroy };
    AVCodecContext *avctx = avcodec_alloc_context3(&ff_vp9_cuvid_decoder.p);
    if (!avctx) abort();
    av_log_set_level(AV_LOG_QUIET);
    CuvidContext *ctx = avctx->priv_data;
    ctx->hwdevice = av_hwdevice_ctx_alloc(AV_HWDEVICE_TYPE_CUDA);
    if (!ctx->hwdevice) abort();
    AVCUDADeviceContext *hw = ((AVHWDeviceContext *)ctx->hwdevice->data)->hwctx;
    hw->cuda_ctx = (CUcontext)(uintptr_t)11;
    ctx->cvdl = &decoder; ctx->cudl = &cuda; ctx->nb_surfaces = 8;
    ctx->frame_queue = av_fifo_alloc2(8, sizeof(CuvidParsedFrame), 0);
    ctx->key_frame = av_calloc(8, sizeof(*ctx->key_frame)); ctx->cuparse_ext = av_mallocz(sizeof(*ctx->cuparse_ext));
    if (!ctx->frame_queue || !ctx->key_frame || !ctx->cuparse_ext) abort();
    uint8_t bytes[] = { 0x11, 0x43, 0x57, 0x9c };
    for (history = 0; history < 8192; history++) {
        calls = 0; av_fifo_reset2(ctx->frame_queue);
        ctx->cuparser = (history & 8) ? NULL : (CUvideoparser)(uintptr_t)3;
        ctx->cudecoder = (history & 16) ? NULL : (CUvideodecoder)(uintptr_t)5;
        ctx->cuparseinfo.CodecType = cudaVideoCodec_VP9; ctx->cuparseinfo.ulMaxDisplayDelay = history % 6;
        ctx->deint_mode = history % 3; ctx->deint_mode_current = (history >> 2) % 3;
        ctx->drop_second_field = (history >> 4) & 1; ctx->progressive_sequence = history & 1;
        ctx->decoder_flushing = (history >> 4) % 5 == 0; ctx->internal_error = (history & 128) ? AVERROR_INVALIDDATA : 0;
        ctx->prev_pts = -23; ctx->cuparse_ext->format.seqhdr_data_length = history & 3;
        for (unsigned i = 0; i < 3; i++) ctx->cuparse_ext->raw_seqhdr_data[i] = 23 + i;
        for (unsigned i = 0; i < history % 8; i++) { CuvidParsedFrame f = { .dispinfo.picture_index = 9 + i }; av_fifo_write(ctx->frame_queue, &f, 1); }

        CUVIDPARSERDISPINFO show = { .picture_index = history & 7, .progressive_frame = !ctx->progressive_sequence,
                                     .top_field_first = (history >> 1) & 1, .timestamp = 1024 + history };
        word(cuvid_handle_picture_display(avctx, &show)); word(cuvid_is_buffer_full(avctx));
        AVPacket packet = { .pts = (history & 32) ? AV_NOPTS_VALUE : (int64_t)history - 2050, .data = bytes, .size = history % 5 };
        avctx->pkt_timebase = (AVRational){ (history & 64) ? 0 : 1, 90000 };
        word(cuvid_decode_packet(avctx, history % 11 == 0 ? NULL : &packet));
        word(ctx->decoder_flushing); word(av_fifo_can_read(ctx->frame_queue));
        CuvidParsedFrame delivered;
        while (av_fifo_read(ctx->frame_queue, &delivered, 1) == 0) {
            word(delivered.dispinfo.picture_index); word(delivered.dispinfo.timestamp); word(delivered.dispinfo.progressive_frame);
            word(delivered.dispinfo.top_field_first); word(delivered.is_deinterlacing); word(delivered.second_field);
        }
        CUVIDPICPARAMS info = { .CurrPicIdx = history & 7, .intra_pic_flag = (history >> 3) & 1 };
        ctx->key_frame[info.CurrPicIdx] = history % 3;
        word(cuvid_handle_picture_decode(avctx, &info)); word(ctx->internal_error); word(ctx->key_frame[info.CurrPicIdx]);
        decoder.cuvidGetDecoderCaps = history % 7 ? get_caps : NULL;
        const int depths[] = { 8, 10, 12, 9 };
        word(cuvid_test_capabilities(avctx, &ctx->cuparseinfo, history % 4440, (history * 9) % 2260, depths[history % 4], history & 1, (history >> 1) & 1));
        word(ctx->caps8.bIsSupported); word(ctx->caps10.bIsSupported); word(ctx->caps12.bIsSupported);
        cuvid_flush(avctx); word(!!ctx->cuparser); word(!!ctx->cudecoder); word(ctx->prev_pts); word(ctx->decoder_flushing); word(calls);
    }
    ctx->cvdl = NULL; ctx->cudl = NULL; hw->cuda_ctx = NULL;
    av_fifo_freep2(&ctx->frame_queue); av_freep(&ctx->key_frame); av_freep(&ctx->cuparse_ext); av_buffer_unref(&ctx->hwdevice);
    avcodec_free_context(&avctx);
    return 0;
}
