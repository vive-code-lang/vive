/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_gif_images.h>
#include <vive_gif_decoder_planes.h>
#include <value-results/vive_gif_image_screen.h>
#include <value-results/vive_gif_next_image.h>
#include <value-results/vive_gif_image_descriptor.h>

typedef struct GifCanvas {
    uint8_t *base;
    size_t size, first, step;
    int pitch;
} GifCanvas;

static int gif_canvas_view(const AVFrame *frame, const AVPacket *pkt, size_t available,
                           GifCanvas *view)
{
    const size_t bytes = (size_t)frame->width * 4;
    uint64_t low, step;
    int ret = ff_vive_bind_decoder_plane(frame, 0, pkt, ff_vive_decoder_packet_readable(pkt, available),
                                         bytes, frame->height, vive_gif_decoder_plane, &low, &step);
    if (ret < 0 || (frame->height > 1 && step < bytes))
        return AVERROR_INVALIDDATA;
    const size_t travel = (frame->height - 1) * step;
    view->base = (uint8_t *)(uintptr_t)low;
    view->size = travel + bytes;
    view->pitch = frame->linesize[0];
    view->first = view->pitch < 0 ? travel : 0;
    view->step = step;
    return 0;
}

/* FFmpeg's general copy-on-write helper copies before a decoder can see a
 * custom buffer. Bind both footprints first, then transfer just visible rows. */
static int gif_get_canvas(GifState *s, int key, AVFrame **temporary, GifCanvas *view,
                          const AVPacket *pkt, size_t available)
{
    AVFrame *old = s->frame;
    int ret;
    if (!key && av_frame_is_writable(old)) {
        if ((ret = ff_reget_buffer(s->avctx, old, FF_REGET_BUFFER_FLAG_READONLY)) < 0)
            return ret;
        return gif_canvas_view(old, pkt, available, view);
    }
    AVFrame *next = *temporary = av_frame_alloc();
    if (!next)
        return AVERROR(ENOMEM);
    if ((ret = ff_get_buffer(s->avctx, next, AV_GET_BUFFER_FLAG_REF)) < 0 ||
        (ret = gif_canvas_view(next, pkt, available, view)) < 0)
        return ret;
    if (old->data[0]) {
        const AVPacket empty = { 0 };
        const size_t row = (size_t)old->width * 4;
        GifCanvas previous;
        if ((ret = gif_canvas_view(old, &empty, 0, &previous)) < 0)
            return ret;
        if (!vive_gif_canvases_disjoint((uintptr_t)previous.base, row, old->height, previous.step,
                       (uintptr_t)view->base, (size_t)next->width * 4, next->height, view->step))
            return AVERROR_INVALIDDATA;
        if (!key && !vive_gif_copy_canvas(previous.base, previous.size, view->base, view->size,
                                          previous.first, (int64_t)previous.pitch, view->first,
                                          (int64_t)view->pitch, row, old->height))
            return AVERROR_INVALIDDATA;
    }
    return 0;
}

static int gif_checked_decode(AVCodecContext *avctx, AVFrame *rframe, int *got, AVPacket *pkt)
{
    GifState *s = avctx->priv_data;
    const size_t available = ff_vive_packet_available(pkt);
    const uint8_t *data = pkt->data;
    if (pkt->size <= 0 || (size_t)pkt->size > available)
        return AVERROR_INVALIDDATA;
    const size_t length = pkt->size;
    const int key = vive_gif_codec_signature(data, length);
    size_t after = 0;
    int ret, cols = s->screen_width, rows = s->screen_height, global = s->has_global_palette;
    uint32_t colors[2] = { s->bg_color, s->trans_color };
    if (key) {
        s->keyframe_ok = 0;
        struct vive_gif_image_screen_result screen = vive_gif_image_screen(data, length,
            (uint8_t *)s->global_palette, sizeof(s->global_palette), HAVE_BIGENDIAN);
        if (!screen.ok)
            return AVERROR_INVALIDDATA;
        cols = screen.out_columns;
        rows = screen.out_rows;
        global = screen.out_global;
        colors[0] = screen.out_background;
        if ((ret = ff_set_dimensions(avctx, cols, rows)) < 0)
            return ret;
        if (screen.out_aspect)
            avctx->sample_aspect_ratio = (AVRational){ screen.out_aspect + 15, 64 };
        after = screen.out_after;
        av_fast_malloc(&s->idx_line, &s->idx_line_size, cols);
        if (!s->idx_line)
            return AVERROR(ENOMEM);
    } else if (!s->keyframe_ok) {
        return AVERROR_INVALIDDATA;
    }
    struct vive_gif_next_image_result control = vive_gif_next_image(data, length, after);
    if (!control.ok)
        return AVERROR_INVALIDDATA;
    if (control.out_eof)
        return AVERROR_EOF;
    struct vive_gif_image_descriptor_result plan = vive_gif_image_descriptor(data, length,
        control.out_descriptor, cols, rows, global, (uint8_t *)s->local_palette, sizeof(s->local_palette), HAVE_BIGENDIAN);
    if (!plan.ok)
        return AVERROR_INVALIDDATA;
    after = plan.out_after;
    ret = ff_lzw_decode_init(s->lzw, plan.out_minimum, data + after, length - after, FF_LZW_GIF);
    if (ret < 0)
        return ret;
    if (control.out_disposal == GCE_DISPOSAL_RESTORE) {
        const size_t bytes = (size_t)plan.out_draw_width * 4 * plan.out_draw_height;
        unsigned int capacity = s->stored_img_size;
        uint8_t *saved = av_fast_realloc(s->stored_img, &capacity, bytes);
        if (!saved)
            return AVERROR(ENOMEM);
        s->stored_img = saved;
        s->stored_img_size = capacity;
    }

    AVFrame *temporary = NULL;
    GifCanvas view;
    ret = gif_get_canvas(s, key, &temporary, &view, pkt, available);
    if (ret < 0)
        goto done;
    if (!vive_gif_prepare_canvas(s->previous, sizeof(s->previous), view.base, view.size, view.first,
            (int64_t)view.pitch, cols, rows, s->stored_img, s->stored_img_size,
            plan.out_left, plan.out_top, plan.out_draw_width, plan.out_draw_height,
            (const uint8_t *)colors, sizeof(colors), control.out_alpha, global, key, control.out_disposal)) {
        ret = AVERROR_INVALIDDATA;
        goto done;
    }
    const uint32_t *palette = plan.out_local ? s->local_palette : s->global_palette;
    for (unsigned y = 0; y < plan.out_draw_height; y++) {
        if (ff_lzw_decode(s->lzw, s->idx_line, plan.out_read_width) != plan.out_read_width)
            break;
        if (!vive_gif_paint_row(view.base, view.size, view.first, (int64_t)view.pitch, plan.out_left, plan.out_top,
                plan.out_draw_width, plan.out_draw_height, y, plan.out_interlace, s->idx_line, plan.out_read_width,
                (const uint8_t *)palette, AVPALETTE_SIZE, control.out_alpha)) {
            ret = AVERROR_INVALIDDATA;
            goto done;
        }
    }
    ret = ff_lzw_decode_tail(s->lzw);
    if (ret < 0 || (size_t)ret > length - after) {
        ret = AVERROR_INVALIDDATA;
        goto done;
    }
    after += ret;
    if ((ret = av_frame_ref(rframe, temporary ? temporary : s->frame)) < 0)
        goto done;
    if (temporary) {
        av_frame_unref(s->frame);
        av_frame_move_ref(s->frame, temporary);
    }
    s->screen_width = cols;
    s->screen_height = rows;
    s->has_global_palette = global;
    s->bg_color = colors[0];
    s->keyframe_ok = 1;
    rframe->pict_type = key ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    rframe->flags = key ? AV_FRAME_FLAG_KEY : 0;
    *got = 1;
    ret = after;
done:
    av_frame_free(&temporary);
    return ret;
}
