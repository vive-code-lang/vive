/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_webp_decoder.h>
#include <vive_webp_decoder_planes.h>
#include <vive_webp_entropy_image.h>
#include <value-results/vive_webp_registered_packet.h>
#include <value-results/vive_webp_registered_chunk.h>
#include <value-results/vive_webp_registered_alpha_span.h>

enum WebPAction {
    WEBP_FINISHED, WEBP_VP8, WEBP_VP8L, WEBP_CANVAS, WEBP_EXIF, WEBP_ICCP,
    WEBP_ALPHA, WEBP_EXTRA_METADATA, WEBP_UNSUPPORTED, WEBP_UNKNOWN
};

typedef struct WebPPlane {
    uint8_t *base;
    size_t size, first;
    int pitch;
} WebPPlane;

static int webp_plane(AVFrame *frame, int index, const AVPacket *pkt,
                      size_t available, size_t width, int height, WebPPlane *view)
{
    uint64_t low, step;
    int ret = ff_vive_bind_decoder_plane(frame, index, pkt,
                  ff_vive_decoder_packet_readable(pkt, available), width, height,
                  vive_webp_decoder_plane, &low, &step);
    if (ret < 0)
        return ret;
    size_t travel = (height - 1) * step;
    view->base = (uint8_t *)(uintptr_t)low;
    view->size = travel + width;
    view->pitch = frame->linesize[index];
    view->first = view->pitch < 0 ? travel : 0;
    return 0;
}

static int webp_lossless_pixels(const AVPacket *pkt, size_t available, size_t offset, size_t size,
                                int w, int h, uint8_t **argb)
{
    size_t readable = FFMIN(size + AV_INPUT_BUFFER_PADDING_SIZE,
                            ff_vive_decoder_packet_readable(pkt, available) - offset);
    int error = webp_entropy_argb(pkt->data + offset, readable, size, w, h, argb);
    return error == ENOMEM ? AVERROR(ENOMEM) : error ? AVERROR_INVALIDDATA : 0;
}

static int webp_checked_still(AVCodecContext *avctx, AVFrame *frame, const AVPacket *pkt,
                              size_t available, const struct vive_webp_registered_chunk_result *chunk,
                              const uint8_t *state, size_t state_size)
{
    const int lossless = chunk->out_action == WEBP_VP8L;
    const uint8_t *src = pkt->data + chunk->out_payload;
    const int w = chunk->out_width, h = chunk->out_height;
    const int cw = (w + 1) / 2, ch = (h + 1) / 2;
    struct vive_webp_registered_alpha_span_result alpha = vive_webp_registered_alpha_span(state, state_size);
    if (!alpha.ok)
        return AVERROR_INVALIDDATA;
    if (!lossless && avctx->skip_frame >= AVDISCARD_ALL)
        return AVERROR_INVALIDDATA;
    int ret = ff_set_dimensions(avctx, w, h);
    if (ret < 0)
        return ret;
    avctx->pix_fmt = lossless ? AV_PIX_FMT_ARGB : alpha.out_enabled ? AV_PIX_FMT_YUVA420P : AV_PIX_FMT_YUV420P;
    if (!lossless) {
        if ((chunk->out_detail >> 2) > 3)
            av_log(avctx, AV_LOG_WARNING, "Unknown profile %d\n", (int)(chunk->out_detail >> 2));
        if (!(chunk->out_detail & 2))
            avctx->colorspace = AVCOL_SPC_BT470BG;
        else
            av_log(avctx, AV_LOG_WARNING, "Unspecified colorspace\n");
        avctx->color_range = chunk->out_detail & 1 ? AVCOL_RANGE_JPEG : AVCOL_RANGE_MPEG;
    }
    frame->width = w;
    frame->height = h;
    frame->format = avctx->pix_fmt;
    if ((ret = ff_thread_get_buffer(avctx, frame, lossless ? 0 : AV_GET_BUFFER_FLAG_REF)) < 0)
        return ret;
    WebPPlane plane[4];
    const int count = lossless ? 1 : alpha.out_enabled ? 4 : 3;
    for (int i = 0; i < count; ++i) {
        const size_t width = lossless ? (size_t)w * 4 : i == 1 || i == 2 ? cw : w;
        const int rows = i == 1 || i == 2 ? ch : h;
        if ((ret = webp_plane(frame, i, pkt, available, width, rows, &plane[i])) < 0)
            return ret;
    }
    uint8_t *argb = NULL, *work = NULL;
    if (lossless) {
        ret = webp_lossless_pixels(pkt, available, chunk->out_payload, chunk->out_size, w, h, &argb);
        if (ret < 0)
            goto done;
        if (!vive_webp_blit_rows(argb, (size_t)w*h*4, plane[0].base, plane[0].size,
                                 0, (size_t)w*4, plane[0].first, (int64_t)plane[0].pitch, (size_t)w*4, h)) {
            ret = AVERROR_INVALIDDATA;
            goto done;
        }
        frame->flags |= AV_FRAME_FLAG_LOSSLESS;
#if FF_API_CODEC_PROPS
FF_DISABLE_DEPRECATION_WARNINGS
        avctx->properties |= FF_CODEC_PROPERTY_LOSSLESS;
FF_ENABLE_DEPRECATION_WARNINGS
#endif
    } else {
        size_t cols = (w+15)/16, blocks = cols*((h+15)/16);
        size_t modes = blocks*32, contexts = (cols+1)*9, luma = blocks*256, chroma = blocks*64;
        uint8_t cfg[1184], coeff[800], edge[64], partitions[64], states[72];
        uint64_t macroblocks;
        work = av_malloc(modes+contexts+luma+2*chroma);
        if (!work) {
            ret = AVERROR(ENOMEM);
            goto done;
        }
        uint8_t *context = work + modes, *y = context + contexts, *u = y + luma, *v = u + chroma;
        if (!vive_webp_vp8_raster(src, pkt->size - chunk->out_payload, cfg, sizeof(cfg), work, modes, context, contexts,
                                  coeff, sizeof(coeff), edge, sizeof(edge), partitions, sizeof(partitions),
                                  states, sizeof(states), y, luma, u, chroma, v, chroma,
                                  chunk->out_size, avctx->skip_loop_filter < AVDISCARD_ALL, 1, &macroblocks)) {
            ret = AVERROR_INVALIDDATA;
            goto done;
        }
        const uint8_t *planes[] = {y, u, v};
        for (int i = 0; i < 3; ++i) {
            if (!vive_webp_vp8_plane(planes[i], i ? chroma : luma, plane[i].base, plane[i].size,
                                    plane[i].first, (int64_t)plane[i].pitch, i ? cw : w, i ? ch : h,
                                    cols, i ? 8 : 16, macroblocks)) {
                ret = AVERROR_INVALIDDATA;
                goto done;
            }
        }
        if (alpha.out_enabled) {
            const uint8_t *samples = pkt->data + alpha.out_payload;
            size_t bytes = alpha.out_size;
            if (alpha.out_compressed) {
                ret = webp_lossless_pixels(pkt, available, alpha.out_payload, bytes, w, h, &argb);
                if (ret < 0)
                    goto done;
                samples = argb;
                bytes = (size_t)w*h*4;
            }
            if (!vive_webp_registered_alpha(samples, bytes, plane[3].base, plane[3].size,
                                            plane[3].first, (int64_t)plane[3].pitch,
                                            w, h, alpha.out_compressed, alpha.out_filter)) {
                ret = AVERROR_INVALIDDATA;
                goto done;
            }
        }
    }
    frame->pict_type = AV_PICTURE_TYPE_I;
    frame->flags |= AV_FRAME_FLAG_KEY;
done:
    free(argb);
    av_free(work);
    return ret;
}

static int webp_checked_decode(AVCodecContext *avctx, AVFrame *frame, int *got, AVPacket *pkt)
{
    const size_t available = ff_vive_packet_available(pkt);
    uint8_t state[15] = {0};
    unsigned canvas_w = 0, canvas_h = 0;
    int has_exif = 0;
    *got = 0;
    if (pkt->size < 0 || (size_t)pkt->size > available)
        return AVERROR_INVALIDDATA;
    struct vive_webp_registered_packet_result packet = vive_webp_registered_packet(pkt->data, pkt->size);
    if (!packet.ok)
        return AVERROR_INVALIDDATA;
    size_t at = packet.out_first;
    for (;;) {
        struct vive_webp_registered_chunk_result chunk = vive_webp_registered_chunk(pkt->data, pkt->size, state, sizeof(state), at, has_exif);
        if (!chunk.ok)
            return AVERROR_INVALIDDATA;
        at = chunk.out_next;
        int ret = 0;
        switch (chunk.out_action) {
        case WEBP_FINISHED:
            *got = 1;
            return pkt->size;
        case WEBP_VP8:
        case WEBP_VP8L:
            if (canvas_w && canvas_w != chunk.out_width)
                av_log(avctx, AV_LOG_WARNING, "Width mismatch. %u != %u\n", canvas_w, (unsigned)chunk.out_width);
            if (canvas_h && canvas_h != chunk.out_height)
                av_log(avctx, AV_LOG_WARNING, "Height mismatch. %u != %u\n", canvas_h, (unsigned)chunk.out_height);
            ret = webp_checked_still(avctx, frame, pkt, available, &chunk, state, sizeof(state));
            if (ret >= 0)
                *got = 1;
            break;
        case WEBP_CANVAS:
            canvas_w = chunk.out_width;
            canvas_h = chunk.out_height;
            ret = av_image_check_size(canvas_w, canvas_h, 0, avctx);
            break;
        case WEBP_EXIF: {
            if (chunk.out_detail)
                av_log(avctx, AV_LOG_WARNING, "EXIF chunk present, but Exif bit not set in the VP8X header\n");
            AVBufferRef *exif = av_buffer_alloc(chunk.out_size);
            if (exif) {
                has_exif = 1;
                memcpy(exif->data, pkt->data + chunk.out_payload, chunk.out_size);
                if (ff_decode_exif_attach_buffer(avctx, frame, &exif, AV_EXIF_TIFF_HEADER) < 0)
                    av_log(avctx, AV_LOG_WARNING, "unable to attach EXIF buffer\n");
            } else {
                av_log(avctx, AV_LOG_WARNING, "unable to allocate EXIF buffer\n");
            }
            break;
        }
        case WEBP_ICCP: {
            if (chunk.out_detail)
                av_log(avctx, AV_LOG_WARNING, "ICCP chunk present, but ICC Profile bit not set in the VP8X header\n");
            AVFrameSideData *side = NULL;
            ret = ff_frame_new_side_data(avctx, frame, AV_FRAME_DATA_ICC_PROFILE, chunk.out_size, &side);
            if (ret >= 0 && side)
                memcpy(side->data, pkt->data + chunk.out_payload, chunk.out_size);
            break;
        }
        case WEBP_ALPHA:
            if (chunk.out_detail & 1)
                av_log(avctx, AV_LOG_WARNING, "ALPHA chunk present, but alpha bit not set in the VP8X header\n");
            if (chunk.out_detail & 2)
                av_log(avctx, AV_LOG_VERBOSE, "skipping unsupported ALPHA chunk\n");
            break;
        case WEBP_EXTRA_METADATA:
        case WEBP_UNSUPPORTED:
        case WEBP_UNKNOWN: {
            char tag[5] = {0};
            AV_WB32(tag, chunk.out_detail);
            if (chunk.out_action == WEBP_EXTRA_METADATA)
                av_log(avctx, AV_LOG_VERBOSE, "Ignoring extra %s chunk\n", tag);
            else if (chunk.out_action == WEBP_UNSUPPORTED)
                av_log(avctx, AV_LOG_WARNING, "skipping unsupported chunk: %s\n", tag);
            else
                av_log(avctx, AV_LOG_VERBOSE, "skipping unknown chunk: %s\n", tag);
            break;
        }
        }
        if (ret < 0)
            return ret;
    }
}
