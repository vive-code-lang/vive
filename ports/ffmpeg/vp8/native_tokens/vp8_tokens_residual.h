/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "native_cursor.h"
#include "vp8_tokens.h"

static av_always_inline uint64_t vive_vp8_quantizers(const int16_t pair[2])
{
    return (uint16_t)pair[0] | (uint64_t)(uint16_t)pair[1] << 16;
}

static av_always_inline void vive_vp8_mb_coeffs(VP8Context *s, VP8ThreadData *td, VPXRangeCoder *c,
                                                VP8Macroblock *mb, uint8_t top[9], uint8_t left[9])
{
    uint64_t range, progress;
    const int segment = mb->segment;
    const uint64_t y2 = vive_vp8_quantizers(s->qmat[segment].luma_dc_qmul);
    const uint64_t y  = vive_vp8_quantizers(s->qmat[segment].luma_qmul);
    const uint64_t uv = vive_vp8_quantizers(s->qmat[segment].chroma_qmul);
    if (!vive_vp8_native_mb_coefficients(c->buffer, vive_vp8_span(c), &s->prob->token[0][0][0][0],
            sizeof(s->prob->token), (uint8_t *)td->block, sizeof(td->block),
            (uint8_t *)td->block_dc, sizeof(td->block_dc),
            &td->non_zero_count_cache[0][0], sizeof(td->non_zero_count_cache),
            top, 9, left, 9, c->high, (int64_t)c->bits + 16, c->code_word, mb->mode,
            y2, y, uv, HAVE_BIGENDIAN, &range, &progress)) {
        c->end_reached = 11;
        mb->skip = 1;
        return;
    }
    vive_vp8_cursor(c, range, progress, 6);
    /* Y2 blocks start luma decoding at coefficient one. Walsh can now write
     * coefficient zero through the configured FFmpeg DSP. */
    switch ((progress >> 8) & 31) {
    case 0:
        break;
    case 1:
        s->vp8dsp.vp8_luma_dc_wht_dc(td->block, td->block_dc);
        break;
    default:
        s->vp8dsp.vp8_luma_dc_wht(td->block, td->block_dc);
        break;
    }
    mb->skip |= (progress >> 13) & 1;
}
