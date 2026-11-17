/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Four-byte vectors cross the scalar ABI as x | (y << 16), independent of
 * the native signed halfword layout used in VP56Context. */
static uint64_t vp56_vector_word(VP56mv v)
{
    return (uint16_t)v.x | ((uint64_t)(uint16_t)v.y << 16);
}

static VP56mv vp56_native_vector(uint64_t word)
{
    return (VP56mv){ (int16_t)word, (int16_t)(word >> 16) };
}

bool ff_vp56_motion_candidates(uint64_t state, uint64_t row, uint64_t column, uint64_t reference,
                               uint64_t *selector, uint64_t *first, uint64_t *second)
{
    VP56Context *s = (void *)(uintptr_t)state;
    *selector = vp56_get_vectors_predictors(s, row, column, reference);
    *first = vp56_vector_word(s->vector_candidate[0]);
    *second = vp56_vector_word(s->vector_candidate[1]);
    return true;
}

bool ff_vp56_motion_type(uint64_t state, uint64_t row, uint64_t column, uint64_t kind)
{
    VP56Context *s = (void *)(uintptr_t)state;
    s->mb_type = kind;
    s->macroblocks[row * s->mb_width + column].type = kind;
    return true;
}

bool ff_vp56_motion_adjust(uint64_t state, uint64_t initial, uint64_t *adjusted)
{
    VP56Context *s = (void *)(uintptr_t)state;
    VP56mv v = vp56_native_vector(initial);
    s->parse_vector_adjustment(s, &v);
    *adjusted = vp56_vector_word(v);
    return true;
}

static VP56mb vp56_decode_mv(VP56Context *s, int row, int col)
{
    uint64_t representative;
    av_assert0(vive_vp56_decode_motion((uintptr_t)s,
        (const uint8_t *)s->modelp->mb_type, sizeof(s->modelp->mb_type),
        (uint8_t *)s->mv, sizeof(s->mv), row, col, s->mb_type, HAVE_BIGENDIAN, &representative));
    s->macroblocks[row * s->mb_width + col].mv = vp56_native_vector(representative);
    return s->mb_type;
}

static VP56mb vp56_conceal_mv(VP56Context *s, int row, int col)
{
    uint64_t representative;
    av_assert0(vive_vp56_conceal_motion((uintptr_t)s, (uint8_t *)s->mv, sizeof(s->mv),
                                         row, col, &representative));
    s->macroblocks[row * s->mb_width + col].mv = vp56_native_vector(representative);
    return s->mb_type;
}

static void vp56_add_predictors_dc(VP56Context *s, VP56Frame ref_frame)
{
    size_t above_bytes = (4 * (size_t)s->mb_width + 6) * sizeof(*s->above_blocks);
    av_assert0(vive_vp56_predict_dc((const uint8_t *)s->above_block_idx, sizeof(s->above_block_idx),
        (uint8_t *)s->above_blocks, above_bytes, (uint8_t *)s->left_block, sizeof(s->left_block),
        (uint8_t *)s->prev_dc, sizeof(s->prev_dc), (uint8_t *)s->block_coeff, sizeof(s->block_coeff),
        ref_frame, s->avctx->codec->id == AV_CODEC_ID_VP5, s->idct_scantable[0], s->dequant_dc,
        sizeof(VP56RefDc), offsetof(VP56RefDc, ref_frame), sizeof(s->left_block[0].ref_frame),
        offsetof(VP56RefDc, dc_coeff), HAVE_BIGENDIAN));
}
