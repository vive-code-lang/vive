/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <value-results/vive_png_registered_adam_cursor.h>

/* Bind the active scanline using the packet's decoded rectangle. Packed
 * sub-byte APNG rows follow FFmpeg's byte offset before their final expansion. */
static int png_region_row(const DecodedPNGView *view, const PNGDecContext *s, int y,
                          size_t width, uint8_t **row)
{
    uint64_t at = view->first + (s->y_offset + (int64_t)y) * view->pitch + (size_t)s->x_offset * s->bpp;
    if (at > view->size || width > view->size - at)
        return AVERROR_INVALIDDATA;
    *row = view->base + at;
    return 0;
}

static int png_checked_row(PNGDecContext *s, const DecodedPNGView *view)
{
    uint8_t *row;
    const int kind = s->crow_buf[0];
    uint64_t written;
    int ret;
    if (!s->interlace_type) {
        if ((ret = png_region_row(view, s, s->y, s->row_size, &row)) < 0)
            return ret;
        uint8_t *previous = s->y ? row - view->pitch : s->last_row;
        /* FFmpeg leaves ordinary output bytes intact for an unknown predictor. */
        if (kind < 5 && !vive_png_unfilter(s->crow_buf + 1, s->row_size, previous, s->row_size,
                                          row, s->row_size, kind, s->bpp, &written))
            return AVERROR_INVALIDDATA;
        if (s->filter_type == PNG_FILTER_TYPE_LOCO && s->y &&
            !vive_png_registered_deloco(previous, s->row_size, s->bit_depth,
                                        s->color_type == PNG_COLOR_TYPE_RGB_ALPHA, !HAVE_BIGENDIAN))
            return AVERROR_INVALIDDATA;
        if (++s->y == s->cur_h) {
            s->pic_state |= PNG_ALLIMAGE;
            if (s->filter_type == PNG_FILTER_TYPE_LOCO &&
                !vive_png_registered_deloco(row, s->row_size, s->bit_depth,
                                            s->color_type == PNG_COLOR_TYPE_RGB_ALPHA, !HAVE_BIGENDIAN))
                return AVERROR_INVALIDDATA;
        }
        return 0;
    }
    int consumed = 0;
    for (;;) {
        struct vive_png_registered_adam_cursor_result step =
                vive_png_registered_adam_cursor(s->pass, s->y, s->cur_w, s->cur_h, s->bits_per_pixel, consumed);
        if (!step.ok)
            return AVERROR_INVALIDDATA;
        if (step.out_stop)
            return 0;
        if (step.out_read) {
            if (kind < 5) {
                /* Keep the previous destination for an unrecognized following
                 * filter, as in the original decoder's two rotating buffers. */
                memcpy(s->tmp_row, s->last_row, s->row_size);
                if (!vive_png_unfilter_inplace(s->crow_buf + 1, s->pass_row_size, s->last_row,
                                               s->pass_row_size, kind, s->bpp, &written))
                    return AVERROR_INVALIDDATA;
            } else {
                FFSWAP(uint8_t *, s->last_row, s->tmp_row);
                FFSWAP(unsigned, s->last_row_size, s->tmp_row_size);
            }
            consumed = 1;
        }
        if (step.out_draw) {
            if ((ret = png_region_row(view, s, s->y, s->row_size, &row)) < 0)
                return ret;
            if (!vive_png_registered_adam_scatter(s->last_row, s->pass_row_size, row, s->row_size,
                                                   s->cur_w, s->bits_per_pixel, s->pass))
                return AVERROR_INVALIDDATA;
        }
        s->y = step.out_next_y;
        s->pass = step.out_next_pass;
        if (step.out_reset) {
            memset(s->last_row, 0, s->row_size);
            if (!step.out_finished) {
                s->pass_row_size = step.out_bytes;
                s->crow_size = s->pass_row_size + 1;
            }
        }
        if (step.out_finished) {
            s->pic_state |= PNG_ALLIMAGE;
            return 0;
        }
    }
}

static int png_registered_inflate(PNGDecContext *s, GetByteContext *gb, AVFrame *p, const AVPacket *pkt)
{
    z_stream *z = &s->zstream.zstream;
    DecodedPNGView image;
    int ret = png_output_view(p, pkt, &image);
    if (ret < 0)
        return ret;
    if (s->interlace_type) {
        av_fast_padded_malloc(&s->tmp_row, &s->tmp_row_size, s->row_size);
        if (!s->tmp_row)
            return AVERROR_INVALIDDATA;
    }
    z->avail_in = bytestream2_get_bytes_left(gb);
    z->next_in = gb->buffer;
    while (z->avail_in) {
        int status = inflate(z, Z_PARTIAL_FLUSH);
        if (status != Z_OK && status != Z_STREAM_END) {
            av_log(s->avctx, AV_LOG_ERROR, "inflate returned error %d\n", status);
            return AVERROR_EXTERNAL;
        }
        if (!z->avail_out) {
            if (!(s->pic_state & PNG_ALLIMAGE) && (ret = png_checked_row(s, &image)) < 0)
                return ret;
            z->avail_out = s->crow_size;
            z->next_out = s->crow_buf;
        }
        if (status == Z_STREAM_END && z->avail_in) {
            av_log(s->avctx, AV_LOG_WARNING, "%d undecompressed bytes left in buffer\n", z->avail_in);
            break;
        }
    }
    return 0;
}
