/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jdct.h"

typedef struct JDCTJob {
    AVCodecContext *avctx;
    MPVEncContext *s;
    int16_t (*block)[64];
    MJpegEncHuffmanContext *freq;
    const AVFrame *input;
    AVFrame *clone;
    AVPacket *packet;
    int *got;
} JDCTJob;

typedef struct JDCTTable {
    uint8_t *length, *bits, *values;
    uint16_t *code;
    const uint8_t *default_bits, *default_values;
    size_t capacity;
} JDCTTable;

#define JDCT_TABLE(field, value) (JDCTTable){m->huff_size_##field, m->bits_##field, m->val_##field, \
    m->huff_code_##field, ff_mjpeg_bits_##field, value, sizeof(m->val_##field)}
static JDCTTable jdct_table(MJpegContext *m, unsigned index)
{
    switch (index) {
    case 0: return JDCT_TABLE(dc_luminance, ff_mjpeg_val_dc);
    case 1: return JDCT_TABLE(dc_chrominance, ff_mjpeg_val_dc);
    case 2: return JDCT_TABLE(ac_luminance, ff_mjpeg_val_ac_luminance);
    default: return JDCT_TABLE(ac_chrominance, ff_mjpeg_val_ac_chrominance);
    }
}
#undef JDCT_TABLE

static JDCTJob *jdct_job(uint64_t job) { return (JDCTJob *)(uintptr_t)job; }

static unsigned jdct_format(const MPVEncContext *s)
{
    return s->c.chroma_format == CHROMA_420 ? 0 : s->c.chroma_format == CHROMA_422 ? 1 : 2;
}

bool ff_vive_jdct_entry(uint64_t job, uint64_t table, uint64_t symbol, uint64_t *length, uint64_t *code)
{
    JDCTTable t = jdct_table(jdct_job(job)->s->mjpeg_ctx, table);
    *length = t.length[symbol];
    *code = t.code[symbol];
    return true;
}

bool ff_vive_jdct_put(uint64_t job, uint64_t n, uint64_t value)
{
    put_bits(&jdct_job(job)->s->pb, n, value);
    return true;
}

bool ff_vive_jdct_dc(uint64_t job, uint64_t table, uint64_t delta)
{
    MPVEncContext *s = jdct_job(job)->s;
    JDCTTable t = jdct_table(s->mjpeg_ctx, table);
    ff_mjpeg_encode_dc(&s->pb, (int)delta, t.length, t.code);
    return true;
}

bool ff_vive_jdct_block(uint64_t job, uint64_t index, uint64_t channel, uint64_t table, uint64_t record)
{
    JDCTJob *j = jdct_job(job);
    MPVEncContext *s = j->s;
    MJpegContext *m = s->mjpeg_ctx;
    uint64_t dc, used;
    MJpegHuffmanCode *out = NULL;
    size_t remaining = 0;
    if (record) {
        MJPEGEncContext *main = j->avctx->priv_data;
        out = m->huff_buffer + m->huff_ncode;
        remaining = (main->record_capacity - m->huff_ncode) * sizeof(*out);
    }
    if (!vive_jpeg_dct_block((uint8_t *)j->block[index], sizeof(j->block[index]),
                             s->c.intra_scantable.permutated, 64, (uint8_t *)out, remaining,
                             job, table, (int64_t)s->last_dc[channel], (int64_t)s->c.block_last_index[index],
                             record, HAVE_BIGENDIAN, &dc, &used))
        return false;
    s->last_dc[channel] = (int)dc;
    if (record)
        m->huff_ncode += used;
    return true;
}

static void mjpeg_encode_mb(MPVEncContext *s, int16_t block[][64], int unused_x, int unused_y)
{
    JDCTJob j = { .avctx = s->c.avctx, .s = s, .block = block };
    av_assert0(vive_jpeg_dct_macroblock((uintptr_t)&j, jdct_format(s), s->c.width, s->c.mb_x, 0));
    s->i_tex_bits += get_bits_diff(s);
}

static void mjpeg_record_mb(MPVEncContext *s, int16_t block[][64], int unused_x, int unused_y)
{
    JDCTJob j = { .avctx = s->c.avctx, .s = s, .block = block };
    av_assert0(vive_jpeg_dct_macroblock((uintptr_t)&j, jdct_format(s), s->c.width, s->c.mb_x, 1));
}

bool ff_vive_jdct_histogram(uint64_t job)
{
    JDCTJob *j = jdct_job(job);
    MJpegContext *m = j->s->mjpeg_ctx;
    return vive_jpeg_dct_histogram((uint8_t *)m->huff_buffer, m->huff_ncode * sizeof(*m->huff_buffer),
                                   (uint8_t *)j->freq, 4 * sizeof(*j->freq), HAVE_BIGENDIAN);
}

bool ff_vive_jdct_optimize(uint64_t job, uint64_t table)
{
#if CONFIG_MJPEG_ENCODER
    JDCTJob *j = jdct_job(job);
    JDCTTable t = jdct_table(j->s->mjpeg_ctx, table);
    ff_mjpeg_encode_huffman_close(&j->freq[table], t.bits, t.values, t.capacity);
    return true;
#else
    return false;
#endif
}

bool ff_vive_jdct_codes(uint64_t job, uint64_t table, uint64_t defaults)
{
    JDCTTable t = jdct_table(jdct_job(job)->s->mjpeg_ctx, table);
    ff_mjpeg_build_huffman_codes(t.length, t.code, defaults ? t.default_bits : t.bits,
                                 defaults ? t.default_values : t.values);
    return true;
}

bool ff_vive_jdct_costs(uint64_t job)
{
    MPVEncContext *s = jdct_job(job)->s;
    MJpegContext *m = s->mjpeg_ctx;
    if (!vive_jpeg_dct_trellis(m->huff_size_ac_luminance, sizeof(m->huff_size_ac_luminance),
                               m->uni_ac_vlc_len, sizeof(m->uni_ac_vlc_len)) ||
        !vive_jpeg_dct_trellis(m->huff_size_ac_chrominance, sizeof(m->huff_size_ac_chrominance),
                               m->uni_chroma_ac_vlc_len, sizeof(m->uni_chroma_ac_vlc_len)))
        return false;
    s->intra_ac_vlc_length = s->intra_ac_vlc_last_length = m->uni_ac_vlc_len;
    s->intra_chroma_ac_vlc_length = s->intra_chroma_ac_vlc_last_length = m->uni_chroma_ac_vlc_len;
    return true;
}

bool ff_vive_jdct_header(uint64_t job, uint64_t use_slices)
{
    MPVEncContext *s = jdct_job(job)->s;
    ff_mjpeg_encode_picture_header(s->c.avctx, &s->pb, s->c.cur_pic.ptr->f, s->mjpeg_ctx,
                                   s->c.intra_scantable.permutated, 0, s->c.intra_matrix,
                                   s->c.chroma_intra_matrix, use_slices);
    return true;
}

bool ff_vive_jdct_clear_escape(uint64_t job, uint64_t slice)
{
    jdct_job(job)->s->c.enc_contexts[slice]->esc_pos = 0;
    return true;
}

bool ff_vive_jdct_save_escape(uint64_t job)
{
    MPVEncContext *s = jdct_job(job)->s;
    s->esc_pos = put_bytes_count(&s->pb, 0);
    return true;
}

static int mjpeg_amv_encode_picture_header(MPVMainEncContext *main)
{
    MPVEncContext *s = &main->s;
    JDCTJob j = { .avctx = s->c.avctx, .s = s };
    return vive_jpeg_dct_header((uintptr_t)&j, s->c.slice_context_count,
               CONFIG_MJPEG_ENCODER && s->mjpeg_ctx->huffman == HUFFMAN_TABLE_OPTIMAL)
           ? 0 : AVERROR_INVALIDDATA;
}

bool ff_vive_jdct_replay(uint64_t job, uint64_t write, uint64_t *bytes)
{
    MPVEncContext *s = jdct_job(job)->s;
    MJpegContext *m = s->mjpeg_ctx;
    if (!write)
        ((MPVMainEncContext *)s)->header_bits = get_bits_diff(s);
    if (!vive_jpeg_dct_replay((uint8_t *)m->huff_buffer, m->huff_ncode * sizeof(*m->huff_buffer),
                              job, write, HAVE_BIGENDIAN, bytes))
        return false;
    if (write) {
        m->huff_ncode = 0;
        s->i_tex_bits = get_bits_diff(s);
    }
    return true;
}

bool ff_vive_jdct_bit_count(uint64_t job, uint64_t *count)
{
    *count = put_bits_count(&jdct_job(job)->s->pb);
    return true;
}

bool ff_vive_jdct_reserve(uint64_t job, uint64_t threshold, uint64_t growth, uint64_t *result)
{
    *result = (int64_t)ff_mpv_reallocate_putbitbuffer(jdct_job(job)->s, threshold, growth);
    return true;
}

bool ff_vive_jdct_escape(uint64_t job)
{
    MPVEncContext *s = jdct_job(job)->s;
    ff_mjpeg_escape_FF(&s->pb, s->esc_pos);
    return true;
}

bool ff_vive_jdct_marker(uint64_t job, uint64_t value)
{
    put_marker(&jdct_job(job)->s->pb, value);
    return true;
}

bool ff_vive_jdct_reset_dc(uint64_t job, uint64_t value)
{
    MPVEncContext *s = jdct_job(job)->s;
    s->last_dc[0] = s->last_dc[1] = s->last_dc[2] = value;
    return true;
}

int ff_mjpeg_encode_stuffing(MPVEncContext *s)
{
    MJpegEncHuffmanContext freq[4];
    JDCTJob j = { .avctx = s->c.avctx, .s = s, .freq = freq };
    uint64_t ret;
    return vive_jpeg_dct_stuffing((uintptr_t)&j, CONFIG_MJPEG_ENCODER &&
               s->mjpeg_ctx->huffman == HUFFMAN_TABLE_OPTIMAL, s->c.mb_x, s->c.mb_y,
               s->c.mb_height, s->c.slice_context_count, &ret) ? (int)ret : AVERROR_INVALIDDATA;
}

bool ff_vive_jdct_check_format(uint64_t job, uint64_t *result)
{
    *result = (int64_t)ff_mjpeg_encode_check_pix_fmt(jdct_job(job)->avctx);
    return true;
}

bool ff_vive_jdct_diagnose(uint64_t job, uint64_t kind, uint64_t *result)
{
    AVCodecContext *a = jdct_job(job)->avctx;
    *result = (int64_t)AVERROR(EINVAL);
    switch (kind) {
    case 0: av_log(a, AV_LOG_ERROR, "QP RD is no longer compatible with MJPEG or AMV\n"); break;
    case 1: av_log(a, AV_LOG_ERROR, "JPEG does not support resolutions above 65500x65500\n"); break;
    case 2: av_log(a, AV_LOG_ERROR, "Buffer reallocation failed\n"); break;
    case 3:
        av_log(a, AV_LOG_ERROR, "Heights which are not a multiple of 16 might fail with some decoders, "
               "use vstrict=-1 / -strict -1 to use %d anyway.\n", a->height);
        av_log(a, AV_LOG_WARNING, "If you have a device that plays AMV videos, please test if videos "
               "with such heights work with it and report your findings to ffmpeg-devel@ffmpeg.org\n");
        *result = (int64_t)AVERROR_EXPERIMENTAL;
        break;
    }
    return true;
}

bool ff_vive_jdct_start(uint64_t job, uint64_t low, uint64_t high, uint64_t *result)
{
    JDCTJob *j = jdct_job(job);
    j->s->min_qcoeff = (int)low;
    j->s->max_qcoeff = high;
    *result = (int64_t)ff_mpv_encode_init(j->avctx);
    return true;
}

bool ff_vive_jdct_layout(uint64_t job, uint64_t *slices, uint64_t *optimal,
                         uint64_t *macroblocks, uint64_t *format)
{
    MPVEncContext *s = jdct_job(job)->s;
    *slices = s->c.slice_context_count;
    *optimal = s->mjpeg_ctx->huffman == HUFFMAN_TABLE_OPTIMAL;
    *macroblocks = s->c.mb_num;
    *format = jdct_format(s);
    return true;
}

bool ff_vive_jdct_mode(uint64_t job, uint64_t optimal, uint64_t capacity, uint64_t *result)
{
    JDCTJob *j = jdct_job(job);
    MJPEGEncContext *main = j->avctx->priv_data;
    MJpegContext *m = &main->mjpeg;
    m->huff_ncode = 0;
    m->huffman = optimal ? HUFFMAN_TABLE_OPTIMAL : HUFFMAN_TABLE_DEFAULT;
    *result = 0;
    if (optimal) {
        j->s->encode_mb = mjpeg_record_mb;
        main->record_capacity = capacity;
        if (capacity <= SIZE_MAX / sizeof(*m->huff_buffer))
            m->huff_buffer = av_malloc_array(capacity, sizeof(*m->huff_buffer));
        if (!m->huff_buffer)
            *result = (int64_t)AVERROR(ENOMEM);
    }
    return true;
}

static av_cold int mjpeg_encode_init(AVCodecContext *a)
{
    MJPEGEncContext *main = a->priv_data;
    JDCTJob j = { .avctx = a, .s = &main->mpeg.s };
    uint64_t result;
    j.s->mjpeg_ctx = &main->mjpeg;
    main->mpeg.encode_picture_header = mjpeg_amv_encode_picture_header;
    j.s->encode_mb = mjpeg_encode_mb;
    return vive_jpeg_dct_init((uintptr_t)&j, a->width, a->height,
               !!(j.s->mpv_flags & FF_MPV_FLAG_QP_RD), &result) ? (int)result : AVERROR_INVALIDDATA;
}

bool ff_vive_jdct_free(uint64_t job)
{
    MJPEGEncContext *main = jdct_job(job)->avctx->priv_data;
    av_freep(&main->mjpeg.huff_buffer);
    return true;
}

bool ff_vive_jdct_end(uint64_t job)
{
    ff_mpv_encode_end(jdct_job(job)->avctx);
    return true;
}

static av_cold int mjpeg_encode_close(AVCodecContext *a)
{
    JDCTJob j = { .avctx = a };
    return vive_jpeg_dct_close((uintptr_t)&j) ? 0 : AVERROR_INVALIDDATA;
}

bool ff_vive_jdct_clone(uint64_t job, uint64_t *result)
{
    JDCTJob *j = jdct_job(job);
    j->clone = av_frame_clone(j->input);
    *result = j->clone ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

bool ff_vive_jdct_flip(uint64_t job, uint64_t plane, uint64_t last)
{
    AVFrame *f = jdct_job(job)->clone;
    f->data[plane] += (ptrdiff_t)f->linesize[plane] * (int64_t)last;
    f->linesize[plane] = -f->linesize[plane];
    return true;
}

bool ff_vive_jdct_forward(uint64_t job, uint64_t *result)
{
    JDCTJob *j = jdct_job(job);
    *result = (int64_t)ff_mpv_encode_picture(j->avctx, j->packet, j->clone, j->got);
    return true;
}

bool ff_vive_jdct_release(uint64_t job)
{
    av_frame_free(&jdct_job(job)->clone);
    return true;
}

#if CONFIG_AMV_ENCODER
static int amv_encode_picture(AVCodecContext *a, AVPacket *pkt, const AVFrame *input, int *got)
{
    JDCTJob j = { .avctx = a, .s = a->priv_data, .input = input, .packet = pkt, .got = got };
    uint64_t result;
    return vive_jpeg_dct_amv((uintptr_t)&j, a->height, j.s->c.height,
               (int64_t)a->strict_std_compliance, &result) ? (int)result : AVERROR_INVALIDDATA;
}
#endif
