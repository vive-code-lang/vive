/* SPDX-License-Identifier: LGPL-2.1-or-later */
static SnowContext *vseh_ctx(uint64_t h) { return (SnowContext *)(uintptr_t)h; }
bool vseh_header(uint64_t h, uint64_t *key, uint64_t *reset, uint64_t *planes,
                 uint64_t *levels, uint64_t *last)
{
    SnowContext *s = vseh_ctx(h);
    *key = s->keyframe; *reset = s->always_reset; *planes = s->nb_planes;
    *levels = s->spatial_decomposition_count; *last = s->last_spatial_decomposition_count;
    return true;
}
bool vseh_coding(uint64_t h, uint64_t *v, uint64_t *t, uint64_t *n, uint64_t *space,
                 uint64_t *hs, uint64_t *vs, uint64_t *sc, uint64_t *refs)
{
    SnowContext *s = vseh_ctx(h);
    *v = s->version; *t = s->temporal_decomposition_type; *n = s->temporal_decomposition_count;
    *space = s->colorspace_type; *hs = s->chroma_h_shift; *vs = s->chroma_v_shift;
    *sc = s->spatial_scalability; *refs = s->max_ref_frames;
    return true;
}
bool vseh_start(uint64_t h, uint64_t key)
{
    uint8_t state = MID_STATE;
    put_rac(&vseh_ctx(h)->c, &state, key);
    return true;
}
bool vseh_put(uint64_t h, uint64_t kind, uint64_t value, uint64_t is_signed)
{
    SnowContext *s = vseh_ctx(h);
    if (kind) put_symbol(&s->c, s->header_state, (int)value, is_signed);
    else put_rac(&s->c, s->header_state, value);
    return true;
}
bool vseh_reset(uint64_t h)
{
    SnowContext *s = vseh_ctx(h);
    ff_snow_reset_contexts(s);
    s->last_spatial_decomposition_type = s->last_qlog = s->last_qbias = s->last_mv_scale = s->last_block_max_depth = 0;
    for (int i = 0; i < 2; i++) {
        Plane *p = &s->plane[i];
        p->last_htaps = p->last_diag_mc = 0;
        memset(p->last_hcoeff, 0, sizeof(p->last_hcoeff));
    }
    return true;
}
bool vseh_filter(uint64_t h, uint64_t i, uint64_t *taps, uint64_t *diag, uint64_t *changed)
{
    Plane *p = &vseh_ctx(h)->plane[i];
    *taps = p->htaps; *diag = p->diag_mc;
    *changed = p->htaps != p->last_htaps || p->diag_mc != p->last_diag_mc ||
               memcmp(p->hcoeff, p->last_hcoeff, sizeof(p->hcoeff));
    return true;
}
bool vseh_tap(uint64_t h, uint64_t p, uint64_t i, uint64_t *v) { *v = vseh_ctx(h)->plane[p].hcoeff[i]; return true; }
bool vseh_band(uint64_t h, uint64_t p, uint64_t l, uint64_t o, uint64_t *v)
{ *v = vseh_ctx(h)->plane[p].band[l][o].qlog; return true; }
bool vseh_changes(uint64_t h, uint64_t *kind, uint64_t *q, uint64_t *mv, uint64_t *bias, uint64_t *depth)
{
    SnowContext *s = vseh_ctx(h);
    *kind = s->spatial_decomposition_type - s->last_spatial_decomposition_type;
    *q = s->qlog - s->last_qlog; *mv = s->mv_scale - s->last_mv_scale;
    *bias = s->qbias - s->last_qbias; *depth = s->block_max_depth - s->last_block_max_depth;
    return true;
}
bool vseh_remember(uint64_t h, uint64_t part)
{
    SnowContext *s = vseh_ctx(h);
    if (part != 2) {
        Plane *p = &s->plane[part];
        p->last_diag_mc = p->diag_mc; p->last_htaps = p->htaps;
        memcpy(p->last_hcoeff, p->hcoeff, sizeof(p->hcoeff));
    } else {
        s->last_spatial_decomposition_type = s->spatial_decomposition_type; s->last_qlog = s->qlog;
        s->last_qbias = s->qbias; s->last_mv_scale = s->mv_scale;
        s->last_block_max_depth = s->block_max_depth; s->last_spatial_decomposition_count = s->spatial_decomposition_count;
    }
    return true;
}
static void encode_header(SnowContext *s) { vive_snow_encode_header((uintptr_t)s); }
static void update_last_header_values(SnowContext *s) { vive_snow_remember_header((uintptr_t)s, s->keyframe); }
