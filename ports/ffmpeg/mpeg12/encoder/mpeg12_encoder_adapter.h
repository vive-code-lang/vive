/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPEG12_ENCODER_LOCAL
#include VIVE_MPEG12_ENCODER_LOCAL
#else
#include "vive_mpeg12_encoder.h"
#endif

#if CONFIG_MPEG1VIDEO_ENCODER || CONFIG_MPEG2VIDEO_ENCODER
static void mpeg1_encode_motion(MPVEncContext *const s, int value, int fcode)
{
    uint64_t width, pattern;
    if (vive_mpeg12_motion_code((const uint8_t *)ff_mpeg12_mbMotionVectorTable, sizeof(ff_mpeg12_mbMotionVectorTable),
                                (uint32_t)value, fcode, &width, &pattern))
        put_bits(&s->pb, width, pattern);
}

static void mpeg1_encode_block(MPVEncContext *const s, const int16_t block[], int n)
{
    int comp = n < 4 ? 0 : (n & 1) + 1;
    const uint16_t (*vlc)[2] = s->c.mb_intra && s->c.intra_vlc_format ? ff_mpeg2_vlc_table : ff_mpeg1_vlc_table;
    const uint16_t *dc_codes = comp ? ff_mpeg12_vlc_dc_chroma_code : ff_mpeg12_vlc_dc_lum_code;
    const uint8_t *dc_bits = comp ? ff_mpeg12_vlc_dc_chroma_bits : ff_mpeg12_vlc_dc_lum_bits;
    uint64_t used, cache, left, overflow, dc;
    if (!vive_mpeg12_encode_coeffs(s->pb.buf_ptr, s->pb.buf_end - s->pb.buf_ptr,
                                   (const uint8_t *)block, 64 * sizeof(*block), s->c.intra_scantable.permutated, 64,
                                   (const uint8_t *)vlc, sizeof(ff_mpeg1_vlc_table),
                                   mpeg12_max_level, sizeof(mpeg12_max_level), mpeg12_index_run, sizeof(mpeg12_index_run),
                                   dc_bits, 12, (const uint8_t *)dc_codes, 12 * sizeof(*dc_codes),
                                   s->pb.bit_buf, s->pb.bit_left, BUF_BITS, s->c.block_last_index[n] + 1,
                                   (uint32_t)s->last_dc[comp], s->c.mb_intra, s->c.codec_id == AV_CODEC_ID_MPEG2VIDEO,
                                   HAVE_BIGENDIAN, &used, &cache, &left, &overflow, &dc))
        return;
    s->pb.buf_ptr += used;
    s->pb.bit_buf = cache;
    s->pb.bit_left = left;
    if (s->c.mb_intra)
        s->last_dc[comp] = (int32_t)dc;
    while (overflow--) {
        av_log(NULL, AV_LOG_ERROR, "Internal error, put_bits buffer too small\n");
        av_assert2(0);
    }
}
#endif
