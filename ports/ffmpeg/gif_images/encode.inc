/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_gif_images.h>
#include <vive_gif_encoder_planes.h>
#include <value-results/vive_gif_palette_alpha.h>
#include <value-results/vive_gif_compact_palette.h>
#include <value-results/vive_gif_image_crop.h>
#include <value-results/vive_gif_spare_index.h>
#include <value-results/vive_gif_screen_write.h>
#include <value-results/vive_gif_image_write.h>
#include <value-results/vive_gif_write_subblocks.h>

typedef struct GifReadPlane {
    const uint8_t *base;
    size_t size, first;
    int pitch;
} GifReadPlane;

static int gif_source_plane(const AVFrame *frame, int plane, unsigned row, unsigned rows,
                            const AVPacket *packet, GifReadPlane *view)
{
    int ret = ff_vive_bind_encoder_plane(frame, plane, row, rows, packet, packet->size,
                                         vive_gif_encoder_plane);
    if (ret < 0)
        return ret;
    const int pitch = frame->linesize[plane];
    const size_t travel = (uint64_t)(pitch < 0 ? -(int64_t)pitch : pitch) * (rows - 1);
    view->pitch = pitch;
    view->first = pitch < 0 ? travel : 0;
    view->base = frame->data[plane] - view->first;
    view->size = travel + row;
    return 0;
}

static int gif_checked_encode(AVCodecContext *avctx, AVPacket *pkt,
                              const AVFrame *pict, int *got_packet)
{
    GIFContext *s = avctx->priv_data;
    const int w = avctx->width, h = avctx->height;
    GifReadPlane src, last = { 0 }, input_palette;
    const uint8_t *pal = (const uint8_t *)s->palette;
    const uint8_t *map = NULL;
    uint8_t indices[256], seen[256] = { 0 }, compact[AVPALETTE_SIZE];
    int ret, changed = 0, count = 0, transparent, replacement = 256;
    const AVPacket empty = { 0 };
    size_t encoded = 0, at = 0;

    if ((ret = gif_source_plane(pict, 0, w, h, &empty, &src)) < 0)
        return ret;
    if (avctx->pix_fmt == AV_PIX_FMT_PAL8) {
        if ((ret = gif_source_plane(pict, 1, AVPALETTE_SIZE, 1, &empty, &input_palette)) < 0)
            return ret;
        pal = input_palette.base;
        changed = s->palette_loaded ? memcmp(pal, s->palette, AVPALETTE_SIZE) != 0 : !s->use_global_palette;
    }
    const int compare = s->last_frame && !changed;
    if (compare && (ret = gif_source_plane(s->last_frame, 0, w, h, &empty, &last)) < 0)
        return ret;
    struct vive_gif_palette_alpha_result alpha = vive_gif_palette_alpha(pal, AVPALETTE_SIZE, HAVE_BIGENDIAN);
    if (!alpha.ok)
        return AVERROR_INVALIDDATA;
    transparent = avctx->pix_fmt == AV_PIX_FMT_PAL8 ? alpha.out_index : 256;
    struct vive_gif_image_crop_result crop = vive_gif_image_crop(src.base, src.size, src.first, (int64_t)src.pitch,
        last.base, last.size, last.first, (int64_t)last.pitch, w, h, transparent, s->flags & GF_OFFSETTING, compare, s->image);
    if (!crop.ok)
        return AVERROR_INVALIDDATA;
    const unsigned left = crop.out_left, top = crop.out_top, width = crop.out_w, height = crop.out_h;
    const int honor = (s->flags & GF_TRANSDIFF) && compare && crop.out_disposal != GCE_DISPOSAL_BACKGROUND;
    if (changed || !s->use_global_palette) {
        struct vive_gif_compact_palette_result shrunk = vive_gif_compact_palette(pal, AVPALETTE_SIZE,
            indices, sizeof(indices), compact, sizeof(compact));
        if (!shrunk.ok)
            return AVERROR_INVALIDDATA;
        count = shrunk.out_count;
        map = indices;
    }
    const size_t tables = count ? 256 : 0;
    const size_t origin = src.first + (int64_t)top * src.pitch + left;
    if (honor) {
        if (transparent < 256) {
            replacement = map ? map[transparent] : transparent;
        } else {
            struct vive_gif_spare_index_result spare = vive_gif_spare_index(src.base, src.size, origin,
                (int64_t)src.pitch, width, height, map, tables, seen, sizeof(seen));
            if (!spare.ok)
                return AVERROR_INVALIDDATA;
            replacement = spare.out_spare;
        }
    }
    if (crop.out_disposal == GCE_DISPOSAL_BACKGROUND || (!honor && changed))
        replacement = transparent < 256 && map ? map[transparent] : transparent;

    ff_lzw_encode_init(s->lzw, s->buf, s->buf_size, 12, FF_LZW_GIF, 1);
    for (unsigned y = 0; y < height; y++) {
        const uint8_t *row = src.base + (origin + (int64_t)y * src.pitch);
        if (map || (honor && replacement < 256)) {
            const uint8_t *prior = honor && replacement < 256
                ? last.base + (last.first + (int64_t)(top + y) * last.pitch + left) : NULL;
            if (!vive_gif_transform_row(row, width, prior, prior ? width : 0, map, tables,
                                        honor ? replacement : 256, s->tmpl, width))
                return AVERROR_INVALIDDATA;
            row = s->tmpl;
        }
        ret = ff_lzw_encode(s->lzw, row, width);
        if (ret < 0)
            return AVERROR_INVALIDDATA;
        encoded += ret;
    }
    ret = ff_lzw_encode_flush(s->lzw);
    if (ret < 0)
        return AVERROR_INVALIDDATA;
    encoded += ret;
    size_t capacity = encoded + (encoded + 254) / 255 + 1 + 781 + 787;
    if (capacity > INT_MAX)
        return AVERROR(EINVAL);
    if ((ret = ff_alloc_packet(avctx, pkt, capacity)) < 0)
        return ret;
    /* Custom output allocators must not overwrite the active or retained frame. */
    if ((ret = gif_source_plane(pict, 0, w, h, pkt, &src)) < 0 ||
        (avctx->pix_fmt == AV_PIX_FMT_PAL8 && (ret = gif_source_plane(pict, 1, AVPALETTE_SIZE, 1, pkt, &input_palette)) < 0) ||
        (compare && (ret = gif_source_plane(s->last_frame, 0, w, h, pkt, &last)) < 0))
        return ret;
    if (s->image || !avctx->frame_num) {
        const AVRational sar = avctx->sample_aspect_ratio;
        struct vive_gif_screen_write_result screen = vive_gif_screen_write(pkt->data, pkt->size,
            pal, AVPALETTE_SIZE, HAVE_BIGENDIAN, w, h, s->use_global_palette,
            alpha.out_index < 256 ? alpha.out_index : DEFAULT_TRANSPARENCY_INDEX,
            sar.num > 0 ? sar.num : 0, sar.den > 0 ? sar.den : 0);
        if (!screen.ok)
            return AVERROR_INVALIDDATA;
        at = screen.out_size;
    }
    struct vive_gif_image_write_result image = vive_gif_image_write(pkt->data + at, pkt->size - at,
        compact, count ? sizeof(compact) : 0, count, HAVE_BIGENDIAN, left, top, width, height, crop.out_disposal, replacement);
    if (!image.ok)
        return AVERROR_INVALIDDATA;
    at += image.out_size;
    struct vive_gif_write_subblocks_result blocks = vive_gif_write_subblocks(s->buf, encoded, pkt->data + at, pkt->size - at);
    if (!blocks.ok)
        return AVERROR_INVALIDDATA;
    at += blocks.out_size;
    if (!s->image) {
        if (!s->last_frame && !(s->last_frame = av_frame_alloc()))
            return AVERROR(ENOMEM);
        if ((ret = av_frame_replace(s->last_frame, pict)) < 0)
            return ret;
    }
    if (avctx->pix_fmt == AV_PIX_FMT_PAL8 && !s->palette_loaded) {
        memcpy(s->palette, pal, AVPALETTE_SIZE);
        s->palette_loaded = 1;
    }
    pkt->size = at;
    if (s->image || !avctx->frame_num)
        pkt->flags |= AV_PKT_FLAG_KEY;
    *got_packet = 1;
    return 0;
}
