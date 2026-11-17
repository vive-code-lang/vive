/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/Theora decoder, Copyright (C) The FFmpeg project. */
#ifdef VIVE_VP3_TOKENS_LOCAL
#include VIVE_VP3_TOKENS_LOCAL
#else
#include "vp3_tokens_vive.h"
#endif

#ifdef VIVE_VP3_TOKEN_READER
typedef struct {
    Vp3DecodeContext *s;
    GetBitContext *gb;
} VP3TokenReader;

_Static_assert(sizeof(Vp3Fragment) == 4 && offsetof(Vp3Fragment, coding_method) == 2,
               "VP3 fragment layout");

bool ff_vp3t_bits(uint64_t opaque, uint64_t width, uint64_t *value)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    *value = get_bits(r->gb, width);
    return true;
}

bool ff_vp3t_left(uint64_t opaque, uint64_t *left)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    *left = (int64_t)get_bits_left(r->gb);
    return true;
}

bool ff_vp3t_vlc(uint64_t opaque, uint64_t book, uint64_t *value)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    *value = (int64_t)get_vlc2(r->gb, r->s->coeff_vlc->vlc_tabs[book], 11, 3);
    return true;
}

bool ff_vp3t_mark(uint64_t opaque, uint64_t plane, uint64_t level, uint64_t offset)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    r->s->dct_tokens[plane][level] = r->s->dct_tokens_base + offset;
    return true;
}

bool ff_vp3t_coded(uint64_t opaque, uint64_t plane, uint64_t ordinal, uint64_t *fragment)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    *fragment = r->s->coded_fragment_list[plane][ordinal];
    return true;
}

bool ff_vp3t_problem(uint64_t opaque, uint64_t kind, uint64_t value, uint64_t remaining)
{
    VP3TokenReader *r = (void *)(uintptr_t)opaque;
    if (kind == 0)
        av_log(r->s->avctx, AV_LOG_ERROR, "Invalid number of coefficients at level %d\n", (int)value);
    else if (kind == 1)
        av_log(r->s->avctx, AV_LOG_ERROR, "Invalid token %d\n", (int)value);
    else
        av_log(r->s->avctx, AV_LOG_DEBUG, "Invalid zero run of %d with %d coeffs left\n",
               (int)value, (int)remaining);
    return true;
}

static int unpack_dct_coeffs(Vp3DecodeContext *s, GetBitContext *gb)
{
    VP3TokenReader r = { s, gb };
    uint64_t rc;
    return vive_vp3_read_coefficients((uintptr_t)&r, (uint8_t *)s->all_fragments,
            s->fragment_count * sizeof(*s->all_fragments), (uint8_t *)s->num_coded_frags,
            sizeof(s->num_coded_frags), (uint8_t *)s->dct_tokens_base,
            s->fragment_count * (64 * sizeof(int16_t)), s->fragment_width[0], s->fragment_height[0],
            s->fragment_width[1], s->fragment_height[1], !!(s->avctx->flags & AV_CODEC_FLAG_GRAY),
            HAVE_BIGENDIAN, AVERROR_INVALIDDATA, &rc) ? (int)(int64_t)rc : AVERROR_INVALIDDATA;
}

#if CONFIG_VP4_DECODER
_Static_assert(sizeof(VP4Predictor) == 8 && offsetof(VP4Predictor, type) == 4,
               "VP4 predictor layout");

static int vp4_unpack_dct_coeffs(Vp3DecodeContext *s, GetBitContext *gb)
{
    VP3TokenReader r = { s, gb };
    uint8_t positions[3 * 64 * 8], history[64 * 4 + 6 * 6 * 8 + 3 * 4];
    uint64_t rc;
    return vive_vp4_read_coefficients((uintptr_t)&r, (uint8_t *)s->all_fragments,
            s->fragment_count * sizeof(*s->all_fragments), (uint8_t *)s->dct_tokens_base,
            s->fragment_count * (64 * sizeof(int16_t)), positions, sizeof(positions),
            history, sizeof(history), (uint8_t *)s->dc_pred_row,
            s->y_superblock_width * 4 * sizeof(*s->dc_pred_row), s->fragment_width[0],
            s->fragment_height[0], s->fragment_width[1], s->fragment_height[1],
            !!(s->avctx->flags & AV_CODEC_FLAG_GRAY), HAVE_BIGENDIAN, AVERROR_INVALIDDATA,
            &rc) ? (int)(int64_t)rc : AVERROR_INVALIDDATA;
}
#endif
#endif
