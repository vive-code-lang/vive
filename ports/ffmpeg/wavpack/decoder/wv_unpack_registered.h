/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_WV_UNPACK_ROOTS
#include VIVE_WV_UNPACK_ROOTS
#else
#include "wv_unpack_exports.h"
#endif

static int wv_unpack_pcm(WavpackFrameContext *s, GetBitContext *gb, void *left, void *right, int type)
{
    const int has = s->got_extra_bits;
    const unsigned side_bits = has ? s->gb_extra_bits.size_in_bits : 0;
    const size_t plane = (size_t)s->samples * av_get_bytes_per_sample(type);
    uint64_t code, remaining, l, r;
    if (!vive_wv_pcm_unpack(gb->buffer, s->residual_extent,
                            has ? s->gb_extra_bits.buffer : NULL, has ? s->extra_extent : 0,
                            s->residual_state, sizeof(s->residual_state), s->predictor, sizeof(s->predictor),
                            left, plane, right, right ? plane : 0, s->samples, right != NULL,
                            s->pcm_mode,
                            HAVE_BIGENDIAN, s->terms, (uint32_t)s->frame_flags, gb->size_in_bits,
                            UNCHECKED_BITSTREAM_READER ? UINT32_MAX : (unsigned)gb->size_in_bits + 8,
                            side_bits, UNCHECKED_BITSTREAM_READER ? UINT32_MAX : side_bits + 8,
                            AV_INPUT_BUFFER_PADDING_SIZE * 8, has, s->extra_bits, s->and, s->or, s->shift,
                            (uint32_t)s->hybrid_minclip, (uint32_t)s->hybrid_maxclip, s->post_shift,
                            s->float_flag, s->float_shift, s->float_max_exp, s->CRC, s->crc_extra_bits,
                            s->avctx->err_recognition & AV_EF_CRCCHECK, s->avctx->err_recognition & AV_EF_EXPLODE,
                            &code, &remaining, &l, &r))
        return AVERROR_INVALIDDATA;
    return wv_decode_status(s, 0, code, remaining, l, r);
}

