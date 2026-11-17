/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mjpeg_writer.h"

typedef struct {
    PutBitContext *pb;
    AVCodecContext *ctx;
    const MJpegContext *m;
    const uint8_t *permutation;
    const uint16_t *matrix[2];
} ViveJpegWriter;

static inline ViveJpegWriter *jpeg_writer(uint64_t job)
{
    return (ViveJpegWriter *)(uintptr_t)job;
}

typedef struct {
    uint64_t used, cache, free, lost;
} JpegCursor;

static void jpeg_commit_cursor(PutBitContext *pb, JpegCursor p)
{
    pb->buf_ptr += p.used;
    pb->bit_buf = p.cache;
    pb->bit_left = p.free;
    for (uint64_t i = 0; i < p.lost; i++) {
        av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
        av_assert2(0);
    }
}

static bool jpeg_write_field(PutBitContext *pb, uint64_t width, uint64_t value)
{
    JpegCursor p;
    if (!vive_mjpeg_writer_field(pb->buf_ptr, pb->buf_end - pb->buf_ptr, BUF_BITS, width, value,
                                 pb->bit_buf, pb->bit_left, &p.used, &p.cache, &p.free, &p.lost))
        return false;
    jpeg_commit_cursor(pb, p);
    return true;
}

static bool jpeg_flush(PutBitContext *pb)
{
    uint64_t used;
    if (!vive_ff_put_bits_finish(pb->buf_ptr, pb->buf_end - pb->buf_ptr, BUF_BITS, pb->bit_buf,
                                 pb->bit_left, &used))
        return false;
    jpeg_commit_cursor(pb, (JpegCursor){ .used = used, .free = BUF_BITS });
    return true;
}

bool ff_vive_jpeg_writer_put(uint64_t job, uint64_t width, uint64_t value)
{
    return jpeg_write_field(jpeg_writer(job)->pb, width, value);
}

bool ff_vive_jpeg_writer_flush(uint64_t job)
{
    return jpeg_flush(jpeg_writer(job)->pb);
}

bool ff_vive_jpeg_writer_bytes(uint64_t job, const uint8_t *src, size_t size)
{
    PutBitContext *pb = jpeg_writer(job)->pb;
    JpegCursor p;
    if (!vive_mjpeg_writer_octets(src, size, pb->buf_ptr, pb->buf_end - pb->buf_ptr, BUF_BITS,
                                  pb->bit_buf, pb->bit_left, &p.used, &p.cache, &p.free, &p.lost))
        return false;
    jpeg_commit_cursor(pb, p);
    return true;
}

bool ff_vive_jpeg_writer_chunk(uint64_t job, uint64_t i, uint64_t count,
                               const uint8_t *src, size_t length)
{
    PutBitContext *pb = jpeg_writer(job)->pb;
    size_t size = length + 18;
    if (!vive_mjpeg_writer_icc_chunk(src, length, put_bits_ptr(pb), size, i, count))
        return false;
    skip_put_bytes(pb, size);
    return true;
}

bool ff_vive_jpeg_writer_reduced(uint64_t job, uint64_t *numerator, uint64_t *denominator)
{
    AVCodecContext *ctx = jpeg_writer(job)->ctx;
    AVRational original = ctx->sample_aspect_ratio, sar;
    if (!av_reduce(&sar.num, &sar.den, original.num, original.den, 65535))
        av_log(ctx, AV_LOG_WARNING, "Cannot store exact aspect ratio %d:%d\n", original.num, original.den);
    *numerator = sar.num;
    *denominator = sar.den;
    return true;
}

bool ff_vive_jpeg_writer_matrices_differ(uint64_t job, uint64_t *different)
{
    ViveJpegWriter *w = jpeg_writer(job);
    *different = !!memcmp(w->matrix[0], w->matrix[1], 64 * sizeof(uint16_t));
    return true;
}

bool ff_vive_jpeg_writer_quantized(uint64_t job, uint64_t i)
{
    ViveJpegWriter *w = jpeg_writer(job);
    uint8_t wire[64];
    return vive_mjpeg_writer_quant(w->permutation, 64, (const uint8_t *)w->matrix[i], 128,
                                   wire, sizeof(wire), HAVE_BIGENDIAN) &&
           ff_vive_jpeg_writer_bytes(job, wire, sizeof(wire));
}

bool ff_vive_jpeg_writer_huffman(uint64_t job, uint64_t slot, uint64_t optimal, uint64_t *size)
{
    static const uint8_t *const counts[] = { ff_mjpeg_bits_dc_luminance, ff_mjpeg_bits_dc_chrominance,
                                             ff_mjpeg_bits_ac_luminance, ff_mjpeg_bits_ac_chrominance };
    static const uint8_t *const values[] = { ff_mjpeg_val_dc, ff_mjpeg_val_dc,
                                             ff_mjpeg_val_ac_luminance, ff_mjpeg_val_ac_chrominance };
    const uint8_t *bits = counts[slot], *symbols = values[slot];
    uint64_t n;
    if (optimal) {
        const MJpegContext *m = jpeg_writer(job)->m;
        const uint8_t *const b[] = { m->bits_dc_luminance, m->bits_dc_chrominance,
                                     m->bits_ac_luminance, m->bits_ac_chrominance };
        const uint8_t *const v[] = { m->val_dc_luminance, m->val_dc_chrominance,
                                     m->val_ac_luminance, m->val_ac_chrominance };
        bits = b[slot];
        symbols = v[slot];
    }
    return vive_mjpeg_writer_count(bits, 17, &n) &&
           vive_mjpeg_writer_wire_table(job, slot, bits, 17, symbols, n, size);
}

bool ff_vive_jpeg_writer_reserve_length(uint64_t job, uint64_t *anchor)
{
    PutBitContext *pb = jpeg_writer(job)->pb;
    if (!jpeg_flush(pb))
        return false;
    *anchor = put_bits_ptr(pb) - pb->buf;
    return jpeg_write_field(pb, 16, 0);
}

bool ff_vive_jpeg_writer_seal_length(uint64_t job, uint64_t anchor, uint64_t length)
{
    AV_WB16(jpeg_writer(job)->pb->buf + anchor, length);
    return true;
}

static int jpeg_packed(enum AVPixelFormat fmt)
{
    return fmt == AV_PIX_FMT_BGR0 || fmt == AV_PIX_FMT_BGRA || fmt == AV_PIX_FMT_BGR24;
}

static int jpeg_plain_yuv(enum AVPixelFormat fmt)
{
    return fmt == AV_PIX_FMT_YUV420P || fmt == AV_PIX_FMT_YUV422P || fmt == AV_PIX_FMT_YUV444P;
}

static void jpeg_sampling(const AVCodecContext *ctx, uint64_t *n, uint64_t *first, uint64_t *chroma)
{
    int h = 0, v = 0;
    av_pix_fmt_get_chroma_sub_sample(ctx->pix_fmt, &h, &v);
    av_assert0(vive_mjpeg_writer_sampling(ctx->codec_id == AV_CODEC_ID_LJPEG, jpeg_packed(ctx->pix_fmt),
               ctx->pix_fmt == AV_PIX_FMT_YUV444P || ctx->pix_fmt == AV_PIX_FMT_YUVJ444P, h, v,
               n, first, chroma));
}

int ff_mjpeg_add_icc_profile_size(AVCodecContext *ctx, const AVFrame *frame, size_t *max_pkt_size)
{
    const AVFrameSideData *sd = av_frame_get_side_data(frame, AV_FRAME_DATA_ICC_PROFILE);
    size_t size = sd ? sd->size : 0;
    uint64_t code, result;
    av_assert0(vive_mjpeg_writer_capacity(size, *max_pkt_size, SIZE_MAX, &code, &result));
    if (code == 1)
        av_log(ctx, AV_LOG_ERROR, "Cannot store %zu byte ICC profile: too large for JPEG\n", size);
    if (code)
        return AVERROR_INVALIDDATA;
    *max_pkt_size = result;
    return 0;
}

void ff_mjpeg_init_hvsample(const AVCodecContext *ctx, int hsample[4], int vsample[4])
{
    uint64_t n, first, chroma;
    jpeg_sampling(ctx, &n, &first, &chroma);
    for (int i = 0; i < n; i++) {
        int factors = i == 1 || i == 2 ? chroma : first;
        hsample[i] = factors >> 4;
        vsample[i] = factors & 15;
    }
}

void ff_mjpeg_encode_picture_header(AVCodecContext *ctx, PutBitContext *pb, const AVFrame *frame,
                                    const MJpegContext *m, const uint8_t permutation[64], int pred,
                                    const uint16_t luma[64], const uint16_t chroma_matrix[64], int slices)
{
    const uint8_t ident[] = LIBAVCODEC_IDENT, limited[] = "CS=ITU601";
    const AVFrameSideData *icc = frame ? av_frame_get_side_data(frame, AV_FRAME_DATA_ICC_PROFILE) : NULL;
    AVRational sar = ctx->sample_aspect_ratio;
    ViveJpegWriter w = { pb, ctx, m, permutation, { luma, chroma_matrix } };
    uint64_t n, first, chroma;
    jpeg_sampling(ctx, &n, &first, &chroma);
    av_assert0(vive_mjpeg_writer_header((uintptr_t)&w, ident, sizeof(ident), limited, sizeof(limited),
               icc ? icc->data : NULL, icc ? icc->size : 0, ctx->width, ctx->height,
               ctx->codec_id == AV_CODEC_ID_AMV, !m, jpeg_packed(ctx->pix_fmt),
               ctx->pix_fmt == AV_PIX_FMT_BGRA, first, chroma, pred, slices,
               m && m->force_duplicated_matrix, m && m->huffman == HUFFMAN_TABLE_OPTIMAL,
               sar.num > 0 && sar.den > 0, sar.num, sar.den, !!(ctx->flags & AV_CODEC_FLAG_BITEXACT),
               jpeg_plain_yuv(ctx->pix_fmt), ctx->color_range));
}

void ff_mjpeg_escape_FF(PutBitContext *pb, int start)
{
    uint64_t pad, ones, extra;
    av_assert0(vive_mjpeg_writer_padding(put_bits_count(pb), &pad, &ones));
    if (pad)
        av_assert0(jpeg_write_field(pb, pad, ones));
    av_assert0(jpeg_flush(pb));
    uint8_t *data = pb->buf + start;
    av_assert0(vive_mjpeg_writer_escape(data, pb->buf_end - data, put_bits_ptr(pb) - data, &extra));
    if (extra)
        skip_put_bytes(pb, extra);
}

void ff_mjpeg_build_huffman_codes(uint8_t *sizes, uint16_t *codes,
                                  const uint8_t *counts, const uint8_t *symbols)
{
    uint64_t n, slots;
    av_assert0(vive_mjpeg_writer_count(counts, 17, &n));
    av_assert0(vive_mjpeg_writer_extent(symbols, n, &slots));
    av_assert0(vive_mjpeg_writer_codes(counts, 17, symbols, n, sizes, slots,
                                      (uint8_t *)codes, slots * 2, HAVE_BIGENDIAN));
}

void ff_mjpeg_encode_picture_trailer(PutBitContext *pb, int header_bits)
{
    ViveJpegWriter w = { .pb = pb };
    av_assert1((header_bits & 7) == 0);
    av_assert0(vive_mjpeg_writer_trailer((uintptr_t)&w));
}

void ff_mjpeg_encode_dc(PutBitContext *pb, int val, const uint8_t sizes[], const uint16_t codes[])
{
    uint64_t width, bits;
    av_assert0(vive_jpeg_amplitude_bits((int64_t)val, &width, &bits));
    av_assert0(jpeg_write_field(pb, sizes[width], codes[width]));
    if (width)
        av_assert0(jpeg_write_field(pb, width, bits));
}

int ff_mjpeg_encode_check_pix_fmt(AVCodecContext *ctx)
{
    uint64_t allowed;
    av_assert0(vive_mjpeg_writer_range_allowed(ctx->strict_std_compliance > FF_COMPLIANCE_UNOFFICIAL,
                                               jpeg_plain_yuv(ctx->pix_fmt), ctx->color_range, &allowed));
    if (allowed)
        return 0;
    av_log(ctx, AV_LOG_ERROR, "Non full-range YUV is non-standard, set strict_std_compliance "
           "to at most unofficial to use it.\n");
    return AVERROR(EINVAL);
}
