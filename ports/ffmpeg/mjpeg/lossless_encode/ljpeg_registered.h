/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Adapted from the FFmpeg lossless JPEG encoder, copyright (c) 2000–2001
 * Fabrice Bellard, (c) 2003 Alex Beregszaszi and (c) 2003–2004 Michael Niedermayer. */
#include "ljpeg_encode.h"
#include "libavutil/pixdesc.h"

typedef struct LJpegEncContext {
    AVClass *class;
    int vsample[4], hsample[4];
    uint16_t dc_codes[2][12];
    uint8_t dc_sizes[2][12];
    uint8_t *scratch;
    int pred;
} LJpegEncContext;

typedef struct {
    AVCodecContext *avctx;
    const AVFrame *frame;
    AVPacket *packet;
    PutBitContext bits;
} ViveLosslessJpeg;

typedef struct {
    const uint8_t *base;
    size_t bytes;
    uint64_t origin, pitch;
} LjpegPlane;

static LjpegPlane ljpeg_plane(const AVFrame *frame, int index, int width_bytes, int height)
{
    const uint8_t *data = frame->data[index];
    const int64_t pitch = frame->linesize[index];
    AVBufferRef *buffer = av_frame_get_plane_buffer(frame, index);
    if (buffer)
        return (LjpegPlane){ buffer->data, buffer->size,
                             (uintptr_t)data - (uintptr_t)buffer->data, pitch };
    const uint64_t offset = height > 0 ? (uint64_t)(height - 1) * FFABS(pitch) : 0;
    const uint8_t *base = pitch < 0 ? data - offset : data;
    return (LjpegPlane){ base, offset + width_bytes, (uintptr_t)data - (uintptr_t)base, pitch };
}

static uint32_t ljpeg_sampling(const int factors[4])
{
    return factors[0] | factors[1] << 8 | factors[2] << 16;
}

typedef struct { uint64_t used, cache, free, lost; } LjpegPosition;

static void ljpeg_position(PutBitContext *pb, LjpegPosition p)
{
    pb->buf_ptr += p.used;
    pb->bit_buf = p.cache;
    pb->bit_left = p.free;
    for (uint64_t i = 0; i < p.lost; ++i) {
        av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
        av_assert2(0);
    }
}

bool ff_vive_ljpeg_check_format(uint64_t job, uint64_t *status)
{
    *status = (int64_t)ff_mjpeg_encode_check_pix_fmt((AVCodecContext *)(uintptr_t)job);
    return true;
}

bool ff_vive_ljpeg_history(uint64_t job, uint64_t records)
{
    LJpegEncContext *s = ((AVCodecContext *)(uintptr_t)job)->priv_data;
    s->scratch = av_malloc_array(records, 4 * sizeof(uint16_t));
    return s->scratch != NULL;
}

bool ff_vive_ljpeg_tables(uint64_t job)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)job;
    LJpegEncContext *s = avctx->priv_data;
    ff_mjpeg_init_hvsample(avctx, s->hsample, s->vsample);
    ff_mjpeg_build_huffman_codes(s->dc_sizes[0], s->dc_codes[0], ff_mjpeg_bits_dc_luminance, ff_mjpeg_val_dc);
    ff_mjpeg_build_huffman_codes(s->dc_sizes[1], s->dc_codes[1], ff_mjpeg_bits_dc_chrominance, ff_mjpeg_val_dc);
    return true;
}

bool ff_vive_ljpeg_icc(uint64_t job, uint64_t planned, uint64_t *capacity, uint64_t *status)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    size_t size = planned;
    *status = (int64_t)ff_mjpeg_add_icc_profile_size(e->avctx, e->frame, &size);
    *capacity = size;
    return true;
}

bool ff_vive_ljpeg_open_packet(uint64_t job, uint64_t size, uint64_t *status)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    *status = (int64_t)ff_alloc_packet(e->avctx, e->packet, size);
    return true;
}

bool ff_vive_ljpeg_header(uint64_t job, uint64_t *bits)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    LJpegEncContext *s = e->avctx->priv_data;
    init_put_bits(&e->bits, e->packet->data, e->packet->size);
    ff_mjpeg_encode_picture_header(e->avctx, &e->bits, e->frame, NULL, NULL,
                                   s->pred, NULL, NULL, 0);
    *bits = put_bits_count(&e->bits);
    return true;
}

bool ff_vive_ljpeg_packed(uint64_t job, uint64_t width, uint64_t height,
                          uint64_t step, uint64_t components, uint64_t *status)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    LJpegEncContext *s = e->avctx->priv_data;
    PutBitContext *pb = &e->bits;
    LjpegPlane p = ljpeg_plane(e->frame, 0, width * step, height);
    LjpegPosition out;
    if (!vive_ljpeg_enc_packed(p.base, p.bytes, s->scratch, ((size_t)e->avctx->width + 1) * 8,
                               pb->buf_ptr, pb->buf_end - pb->buf_ptr,
                               (const uint8_t *)s->dc_sizes, sizeof(s->dc_sizes),
                               (const uint8_t *)s->dc_codes, sizeof(s->dc_codes),
                               p.origin, p.pitch, width, height, step, components, s->pred,
                               BUF_BITS, HAVE_BIGENDIAN, pb->bit_buf, pb->bit_left,
                               &out.used, &out.cache, &out.free, &out.lost, status))
        return false;
    ljpeg_position(pb, out);
    return true;
}

bool ff_vive_ljpeg_planar(uint64_t job, uint64_t width, uint64_t height, uint64_t *status)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    LJpegEncContext *s = e->avctx->priv_data;
    PutBitContext *pb = &e->bits;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(e->frame->format);
    const int cw = AV_CEIL_RSHIFT((int)width, desc->log2_chroma_w);
    const int ch = AV_CEIL_RSHIFT((int)height, desc->log2_chroma_h);
    LjpegPlane y = ljpeg_plane(e->frame, 0, width, height);
    LjpegPlane cb = ljpeg_plane(e->frame, 1, cw, ch);
    LjpegPlane cr = ljpeg_plane(e->frame, 2, cw, ch);
    LjpegPosition out;
    if (!vive_ljpeg_enc_planar(y.base, y.bytes, cb.base, cb.bytes, cr.base, cr.bytes,
                               pb->buf_ptr, pb->buf_end - pb->buf_ptr,
                               (const uint8_t *)s->dc_sizes, sizeof(s->dc_sizes),
                               (const uint8_t *)s->dc_codes, sizeof(s->dc_codes), width, height,
                               ljpeg_sampling(s->hsample), ljpeg_sampling(s->vsample),
                               y.origin, y.pitch, cb.origin, cb.pitch, cr.origin, cr.pitch,
                               s->pred, BUF_BITS, HAVE_BIGENDIAN, pb->bit_buf, pb->bit_left,
                               &out.used, &out.cache, &out.free, &out.lost, status))
        return false;
    ljpeg_position(pb, out);
    return true;
}

bool ff_vive_ljpeg_full(uint64_t job)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    av_log(e->avctx, AV_LOG_ERROR, "encoded frame too large\n");
    return true;
}

bool ff_vive_ljpeg_seal(uint64_t job, uint64_t header_bits)
{
    ViveLosslessJpeg *e = (ViveLosslessJpeg *)(uintptr_t)job;
    PutBitContext *pb = &e->bits;
    uint64_t written;
    ff_mjpeg_escape_FF(&e->bits, header_bits >> 3);
    ff_mjpeg_encode_picture_trailer(&e->bits, header_bits);
    if (!vive_ff_put_bits_finish(pb->buf_ptr, pb->buf_end - pb->buf_ptr, BUF_BITS,
                                 pb->bit_buf, pb->bit_left, &written))
        return false;
    ljpeg_position(pb, (LjpegPosition){ .used = written, .free = BUF_BITS });
    e->packet->size = put_bytes_output(&e->bits);
    return true;
}

static av_cold int ljpeg_encode_init(AVCodecContext *avctx)
{
    uint64_t result;
    return vive_ljpeg_enc_open((uintptr_t)avctx, avctx->width, &result) ?
           (int)(int64_t)result : AVERROR_INVALIDDATA;
}

static av_cold int ljpeg_encode_close(AVCodecContext *avctx)
{
    LJpegEncContext *s = avctx->priv_data;
    av_freep(&s->scratch);
    return 0;
}

static int ljpeg_encode_frame(AVCodecContext *avctx, AVPacket *packet,
                              const AVFrame *frame, int *got_packet)
{
    LJpegEncContext *s = avctx->priv_data;
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(avctx->pix_fmt);
    const int step = (d->flags & AV_PIX_FMT_FLAG_PLANAR) ? 0 : d->comp[0].step;
    ViveLosslessJpeg job = { .avctx = avctx, .frame = frame, .packet = packet };
    uint64_t status;
    if (!vive_ljpeg_enc_frame((uintptr_t)&job, avctx->width, avctx->height,
                              frame->width, frame->height, step, d->nb_components,
                              s->hsample[0], s->vsample[0], FF_INPUT_BUFFER_MIN_SIZE, &status))
        return AVERROR_INVALIDDATA;
    if (!status)
        *got_packet = 1;
    return (int)(int64_t)status;
}
