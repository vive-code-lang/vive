/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void pattern(void *object, size_t size, uint32_t seed)
{
    uint8_t *p = object;
    for (size_t i = 0; i < size; i++) {
        seed = seed * 1664525u + 1013904223u;
        p[i] = seed >> 24;
    }
}

static void av1_hw_seed(AV1DecContext *s, AV1RawFrameHeader *h,
                        AV1RawSequenceHeader *seq, AVFrame *refs, unsigned k)
{
    pattern(seq, sizeof(*seq), k+1);
    pattern(h, sizeof(*h), k+777);
    pattern(&s->cur_frame.film_grain, sizeof(s->cur_frame.film_grain), k+123);
    pattern(s->cur_frame.gm_params, sizeof(s->cur_frame.gm_params), k+165);
    seq->seq_profile = k % 3;
    seq->color_config.high_bitdepth = (k / 3) & 1;
    seq->color_config.twelve_bit = (k / 6) & 1;
    seq->film_grain_params_present = (k / 2) & 1;
    s->cur_frame.film_grain.apply_grain = k & 1;
    h->frame_type = k % 4;
    h->refresh_frame_flags = k & 1 ? 0 : k;
    h->tile_cols = 1 + k % 64;
    h->tile_rows = 64 - k % 64;
    h->cdef_bits = k % 4;
    h->lr_unit_shift = k % 3;
    h->lr_uv_shift = k & 1;
    h->skip_mode_present = k & 1;
    h->primary_ref_frame = k % 8;
    for (int i = 0; i < 3; i++)
        h->lr_type[i] = (k+i) % 4;
    for (int i = 0; i < 8; i++) {
        refs[i].width = 81*i + 4*k;
        refs[i].height = 55*i + 8*k;
        refs[i].pts = (3*i + k) & 31;
        s->ref[i].f = (i+k)%3 ? &refs[i] : NULL;
        for (int b = 0; b < 8; b++)
            h->feature_enabled[i][b] &= 1;
        s->cur_frame.gm_type[i] = (k+i) % 4;
        h->is_global[i] = (k+i) & 1;
        if (i < 7)
            h->ref_frame_idx[i] = (i+3*k) % 8;
    }
}
