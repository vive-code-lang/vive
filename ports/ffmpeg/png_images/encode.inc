/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_png_encoder.h>
#include <vive_png_encoder_planes.h>
#include <value-results/vive_png_encode_pass.h>
#include <value-results/vive_png_encode_strided_row.h>
#include <value-results/vive_png_registered_compressed.h>
#include <value-results/vive_png_registered_frame_control.h>
#include <value-results/vive_png_registered_inverse.h>

typedef struct PNGPlaneView {
    uint8_t *base;
    size_t size, first;
    int pitch;
} PNGPlaneView;

static int png_active_view(const AVFrame *frame, unsigned index, size_t width, int height,
                           const uint8_t *output, size_t capacity, PNGPlaneView *view)
{
    const AVPacket packet = { .data = (uint8_t *)output };
    int ret = ff_vive_bind_encoder_plane(frame, index, width, height, &packet, capacity,
                                         vive_png_registered_readable);
    if (ret < 0)
        return ret;
    int64_t pitch = frame->linesize[index];
    size_t travel = (size_t)(height - 1) * (pitch < 0 ? -pitch : pitch);
    view->first = pitch < 0 ? travel : 0;
    view->base = frame->data[index] - view->first;
    view->size = travel + width;
    view->pitch = pitch;
    return 0;
}

/* Feeding and resetting the same zlib stream keeps its compressor settings
 * and bitstream identical across ordinary rows and the seven Adam7 passes. */
static int png_deflate_rows(AVCodecContext *avctx, uint8_t *row, size_t size, int finish)
{
    PNGEncContext *s = avctx->priv_data;
    z_stream *z = &s->zstream.zstream;
    z->next_in = row;
    z->avail_in = size;
    while (finish || z->avail_in) {
        int ret = deflate(z, finish ? Z_FINISH : Z_NO_FLUSH);
        if (ret != Z_OK && ret != Z_STREAM_END)
            return -1;
        if (finish || !z->avail_out) {
            size_t length = IOBUF_SIZE - z->avail_out;
            size_t capacity = s->bytestream_end - s->bytestream;
            if (length && capacity > length + 100) {
                struct vive_png_registered_compressed_result chunk =
                    vive_png_registered_compressed(s->buf, length, s->bytestream, capacity, s->sequence_number,
                                                   avctx->codec_id == AV_CODEC_ID_APNG && avctx->frame_num != 0);
                if (!chunk.ok)
                    return AVERROR_INVALIDDATA;
                s->bytestream += chunk.out_written;
                s->sequence_number = chunk.out_next;
            }
            z->avail_out = IOBUF_SIZE;
            z->next_out = s->buf;
        }
        if (ret == Z_STREAM_END)
            break;
    }
    return 0;
}

static int encode_frame(AVCodecContext *avctx, const AVFrame *pict)
{
    PNGEncContext *s = avctx->priv_data;
    size_t row_size = ((size_t)pict->width * s->bits_per_pixel + 7) / 8;
    PNGPlaneView image;
    int ret = png_active_view(pict, 0, row_size, pict->height, s->bytestream,
                              s->bytestream_end - s->bytestream, &image);
    if (ret < 0)
        return ret;
    uint8_t *scratch = av_malloc(3*row_size + 1);
    if (!scratch)
        return AVERROR(ENOMEM);
    uint8_t *row = scratch, *previous = row + row_size, *scan = previous + row_size;
    unsigned layout = (s->bit_depth << 8) | s->color_type;
    s->zstream.zstream.next_out = s->buf;
    s->zstream.zstream.avail_out = IOBUF_SIZE;
    for (int pass = s->is_progressive ? 1 : 0; pass <= (s->is_progressive ? 7 : 0); ++pass) {
        struct vive_png_encode_pass_result shape = vive_png_encode_pass(pict->width, pict->height, layout, pass);
        if (!shape.ok) {
            ret = AVERROR_INVALIDDATA;
            goto done;
        }
        for (uint64_t y = 0; y < shape.out_rows; ++y) {
            struct vive_png_encode_strided_row_result current =
                vive_png_encode_strided_row(image.base, image.size, row, shape.out_rowbytes,
                                            previous, y ? shape.out_rowbytes : 0, scan, row_size + 1,
                                            pict->width, pict->height, layout, pass, y, s->filter_type,
                                            image.first, (int64_t)image.pitch);
            if (!current.ok) {
                ret = AVERROR_INVALIDDATA;
                goto done;
            }
            ret = png_deflate_rows(avctx, scan, current.out_written, 0);
            if (ret < 0)
                goto done;
            FFSWAP(uint8_t *, row, previous);
        }
    }
    ret = png_deflate_rows(avctx, NULL, 0, 1);
done:
    deflateReset(&s->zstream.zstream);
    av_free(scratch);
    return ret;
}

static int apng_do_inverse_blend(AVFrame *output, const AVFrame *input, APNGFctlChunk *fctl, uint8_t bpp)
{
    PNGPlaneView in, out, palette = {0};
    const size_t row = (size_t)input->width * bpp;
    if (png_active_view(input, 0, row, input->height, NULL, 0, &in) < 0 ||
        png_active_view(output, 0, row, input->height, NULL, 0, &out) < 0)
        return -1;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(input->format);
    const int alpha = input->format == AV_PIX_FMT_PAL8 ? 3 :
                      desc->flags & AV_PIX_FMT_FLAG_ALPHA ? (desc->comp[0].depth + 7) / 8 : 0;
    if (alpha == 3 && png_active_view(input, 1, AVPALETTE_SIZE, 1, out.base, out.size, &palette) < 0)
        return -1;
    struct vive_png_registered_inverse_result box =
        vive_png_registered_inverse(in.base, in.size, palette.base, palette.size, out.base, out.size,
                                    in.first, (int64_t)in.pitch, out.first, (int64_t)out.pitch,
                                    input->width, input->height, bpp, fctl->blend_op, alpha, !HAVE_BIGENDIAN);
    if (!box.ok)
        return -1;
    fctl->x_offset = box.out_left;
    fctl->y_offset = box.out_top;
    fctl->width = output->width = box.out_width;
    fctl->height = output->height = box.out_height;
    return 0;
}
