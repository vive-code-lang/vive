/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's public structure fields and allocation, diagnostic and DWT APIs. */
#ifdef VIVE_J2K_GEOMETRY_LOCAL
#include VIVE_J2K_GEOMETRY_LOCAL
#else
#include "j2k_geometry.h"
#endif

typedef struct J2KGeometry {
    AVCodecContext *avctx;
    Jpeg2000Component *comp;
    Jpeg2000CodingStyle *coding;
    Jpeg2000QuantStyle *quant;
} J2KGeometry;

#define JG_PTR(type, handle) ((type *)(uintptr_t)(handle))

static void jg_coordinates(int out[2][2], int x0, int x1, int y0, int y1)
{
    out[0][0] = x0;
    out[0][1] = x1;
    out[1][0] = y0;
    out[1][1] = y1;
}

bool ff_vive_jg_new_tree(uint64_t count, uint64_t *tree)
{
    *tree = (uintptr_t)av_calloc(count, sizeof(Jpeg2000TgtNode));
    return true;
}

bool ff_vive_jg_link(uint64_t tree, uint64_t child, uint64_t parent)
{
    Jpeg2000TgtNode *nodes = JG_PTR(Jpeg2000TgtNode, tree);
    nodes[child].parent = &nodes[parent];
    return true;
}

bool ff_vive_jg_clear_tag(uint64_t tree, uint64_t node, uint64_t value)
{
    Jpeg2000TgtNode *n = JG_PTR(Jpeg2000TgtNode, tree) + node;
    n->val = value;
    n->temp_val = 0;
    n->vis = 0;
    return true;
}

bool ff_vive_jg_wavelet(uint64_t context, uint64_t levels, uint64_t transform, uint64_t *status)
{
    Jpeg2000Component *c = JG_PTR(J2KGeometry, context)->comp;
    *status = ff_jpeg2000_dwt_init(&c->dwt, c->coord, levels, transform);
    return true;
}

bool ff_vive_jg_image(uint64_t context, uint64_t w, uint64_t h, uint64_t *status)
{
    *status = av_image_check_size(w, h, 0, JG_PTR(J2KGeometry, context)->avctx);
    return true;
}

bool ff_vive_jg_diagnostic(uint64_t context, uint64_t code)
{
    J2KGeometry *g = JG_PTR(J2KGeometry, context);
    switch (code) {
    case 0: av_log(g->avctx, AV_LOG_ERROR, "nreslevels2decode %d invalid or uninitialized\n", g->coding->nreslevels2decode); break;
    case 1: av_log(g->avctx, AV_LOG_ERROR, "component size too large\n"); break;
    case 2: av_log(g->avctx, AV_LOG_ERROR, "Unknown quantization format\n"); break;
    case 3: av_log(g->avctx, AV_LOG_ERROR, "stepsize out of range\n"); break;
    }
    return true;
}

bool ff_vive_jg_bounds(uint64_t context, uint64_t original,
                       uint64_t *x0, uint64_t *x1, uint64_t *y0, uint64_t *y1)
{
    Jpeg2000Component *c = JG_PTR(J2KGeometry, context)->comp;
    const int (*bounds)[2] = original ? c->coord_o : c->coord;
    *x0 = bounds[0][0];
    *x1 = bounds[0][1];
    *y0 = bounds[1][0];
    *y1 = bounds[1][1];
    return true;
}

bool ff_vive_jg_samples(uint64_t context, uint64_t floating, uint64_t count, uint64_t *allocated)
{
    Jpeg2000Component *c = JG_PTR(J2KGeometry, context)->comp;
    if (floating) {
        c->i_data = NULL;
        c->f_data = av_calloc(count, sizeof(*c->f_data));
        *allocated = !!c->f_data;
    } else {
        c->f_data = NULL;
        c->i_data = av_calloc(count, sizeof(*c->i_data));
        *allocated = !!c->i_data;
    }
    return true;
}

bool ff_vive_jg_resolutions(uint64_t context, uint64_t count, uint64_t *allocated)
{
    Jpeg2000Component *c = JG_PTR(J2KGeometry, context)->comp;
    c->reslevel = av_calloc(count, sizeof(*c->reslevel));
    *allocated = !!c->reslevel;
    return true;
}

bool ff_vive_jg_coding(uint64_t context, uint64_t *block_x, uint64_t *block_y,
                       uint64_t *layers, uint64_t *qstyle)
{
    J2KGeometry *g = JG_PTR(J2KGeometry, context);
    *block_x = g->coding->log2_cblk_width;
    *block_y = g->coding->log2_cblk_height;
    *layers = g->coding->nlayers;
    *qstyle = g->quant->quantsty;
    return true;
}

bool ff_vive_jg_precinct_logs(uint64_t context, uint64_t level, uint64_t *x, uint64_t *y)
{
    Jpeg2000CodingStyle *s = JG_PTR(J2KGeometry, context)->coding;
    *x = s->log2_prec_widths[level];
    *y = s->log2_prec_heights[level];
    return true;
}

bool ff_vive_jg_level(uint64_t context, uint64_t index, uint64_t bands,
                      uint64_t lx, uint64_t ly, uint64_t nx, uint64_t ny,
                      uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *out)
{
    Jpeg2000ResLevel *r = JG_PTR(J2KGeometry, context)->comp->reslevel + index;
    r->log2_prec_width = lx;
    r->log2_prec_height = ly;
    r->nbands = bands;
    r->num_precincts_x = nx;
    r->num_precincts_y = ny;
    jg_coordinates(r->coord, x0, x1, y0, y1);
    r->band = av_calloc(bands, sizeof(*r->band));
    *out = r->band ? (uintptr_t)r : 0;
    return true;
}

bool ff_vive_jg_quant(uint64_t context, uint64_t global, uint64_t *exponent, uint64_t *mantissa)
{
    Jpeg2000QuantStyle *q = JG_PTR(J2KGeometry, context)->quant;
    *exponent = q->expn[global];
    *mantissa = q->mant[global];
    return true;
}

bool ff_vive_jg_band(uint64_t level, uint64_t index, uint64_t bw, uint64_t bh,
                     uint64_t steps, uint64_t fixed,
                     uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *out)
{
    Jpeg2000Band *b = JG_PTR(Jpeg2000ResLevel, level)->band + index;
    b->log2_cblk_width = bw;
    b->log2_cblk_height = bh;
    b->f_stepsize = av_int2float(steps);
    b->i_stepsize = fixed;
    jg_coordinates(b->coord, x0, x1, y0, y1);
    *out = (uintptr_t)b;
    return true;
}

bool ff_vive_jg_precincts(uint64_t band, uint64_t count, uint64_t *allocated)
{
    Jpeg2000Band *b = JG_PTR(Jpeg2000Band, band);
    b->prec = av_calloc(count, sizeof(*b->prec));
    *allocated = !!b->prec;
    return true;
}

bool ff_vive_jg_precinct(uint64_t band, uint64_t index, uint64_t nx, uint64_t ny,
                         uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *out)
{
    Jpeg2000Prec *p = JG_PTR(Jpeg2000Band, band)->prec + index;
    p->decoded_layers = 0;
    p->nb_codeblocks_width = nx;
    p->nb_codeblocks_height = ny;
    jg_coordinates(p->coord, x0, x1, y0, y1);
    *out = (uintptr_t)p;
    return true;
}

bool ff_vive_jg_tags(uint64_t precinct, uint64_t inclusion, uint64_t tree)
{
    Jpeg2000Prec *p = JG_PTR(Jpeg2000Prec, precinct);
    Jpeg2000TgtNode **dest = inclusion ? &p->cblkincl : &p->zerobits;
    *dest = JG_PTR(Jpeg2000TgtNode, tree);
    return true;
}

bool ff_vive_jg_blocks(uint64_t precinct, uint64_t count, uint64_t *allocated)
{
    Jpeg2000Prec *p = JG_PTR(Jpeg2000Prec, precinct);
    p->cblk = av_calloc(count, sizeof(*p->cblk));
    *allocated = !!p->cblk;
    return true;
}

bool ff_vive_jg_block(uint64_t precinct, uint64_t index,
                      uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *out)
{
    Jpeg2000Cblk *b = JG_PTR(Jpeg2000Prec, precinct)->cblk + index;
    jg_coordinates(b->coord, x0, x1, y0, y1);
    b->lblock = 3;
    b->length = 0;
    b->npasses = 0;
    *out = (uintptr_t)b;
    return true;
}

bool ff_vive_jg_layers(uint64_t block, uint64_t count, uint64_t *allocated)
{
    Jpeg2000Cblk *b = JG_PTR(Jpeg2000Cblk, block);
    b->layers = av_calloc(count, sizeof(*b->layers));
    *allocated = !!b->layers;
    return true;
}

bool ff_vive_jg_existing_level(uint64_t component, uint64_t index,
                               uint64_t *level, uint64_t *bands, uint64_t *count)
{
    Jpeg2000Component *c = JG_PTR(Jpeg2000Component, component);
    Jpeg2000ResLevel *r = c->reslevel ? c->reslevel+index : NULL;
    *level = (uintptr_t)r;
    *bands = r ? r->nbands : 0;
    *count = r ? (uint64_t)r->num_precincts_x * r->num_precincts_y : 0;
    return true;
}

bool ff_vive_jg_existing_band(uint64_t level, uint64_t index, uint64_t *band, uint64_t *precincts)
{
    Jpeg2000ResLevel *r = JG_PTR(Jpeg2000ResLevel, level);
    Jpeg2000Band *b = r->band ? r->band+index : NULL;
    *band = (uintptr_t)b;
    *precincts = b ? (uintptr_t)b->prec : 0;
    return true;
}

bool ff_vive_jg_existing_precinct(uint64_t precincts, uint64_t index, uint64_t *prec,
                                  uint64_t *w, uint64_t *h, uint64_t *zero, uint64_t *incl,
                                  uint64_t *blocks)
{
    Jpeg2000Prec *p = JG_PTR(Jpeg2000Prec, precincts) + index;
    *prec = (uintptr_t)p;
    *w = p->nb_codeblocks_width;
    *h = p->nb_codeblocks_height;
    *zero = (uintptr_t)p->zerobits;
    *incl = (uintptr_t)p->cblkincl;
    *blocks = (uintptr_t)p->cblk;
    return true;
}

bool ff_vive_jg_reset_block(uint64_t blocks, uint64_t index)
{
    Jpeg2000Cblk *b = JG_PTR(Jpeg2000Cblk, blocks) + index;
    b->length = 0;
    b->lblock = 3;
    return true;
}

bool ff_vive_jg_free_tags(uint64_t precinct)
{
    Jpeg2000Prec *p = JG_PTR(Jpeg2000Prec, precinct);
    av_freep(&p->zerobits);
    av_freep(&p->cblkincl);
    return true;
}

bool ff_vive_jg_free_block(uint64_t blocks, uint64_t index)
{
    Jpeg2000Cblk *b = JG_PTR(Jpeg2000Cblk, blocks) + index;
    av_freep(&b->data);
    av_freep(&b->passes);
    av_freep(&b->lengthinc);
    av_freep(&b->data_start);
    av_freep(&b->layers);
    return true;
}

bool ff_vive_jg_free_blocks(uint64_t precinct)
{
    av_freep(&JG_PTR(Jpeg2000Prec, precinct)->cblk);
    return true;
}

bool ff_vive_jg_free_precincts(uint64_t band)
{
    av_freep(&JG_PTR(Jpeg2000Band, band)->prec);
    return true;
}

bool ff_vive_jg_free_bands(uint64_t level)
{
    av_freep(&JG_PTR(Jpeg2000ResLevel, level)->band);
    return true;
}

bool ff_vive_jg_free_component(uint64_t comp)
{
    Jpeg2000Component *c = JG_PTR(Jpeg2000Component, comp);
    ff_dwt_destroy(&c->dwt);
    av_freep(&c->reslevel);
    av_freep(&c->i_data);
    av_freep(&c->f_data);
    return true;
}

int ff_jpeg2000_init_component(Jpeg2000Component *comp, Jpeg2000CodingStyle *codsty,
                               Jpeg2000QuantStyle *qntsty, const int cbps, int dx, int dy,
                               AVCodecContext *avctx)
{
    J2KGeometry g = { avctx, comp, codsty, qntsty };
    uint64_t result;
    av_assert0(vive_j2k_component((uintptr_t)&g, codsty->nreslevels, codsty->nreslevels2decode,
                                  codsty->transform, cbps, av_codec_is_encoder(avctx->codec),
                                  avctx->max_pixels / sizeof(Jpeg2000Prec),
                                  AV_INPUT_BUFFER_PADDING_SIZE / sizeof(*comp->i_data),
                                  AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME, AVERROR(ENOMEM), &result));
    return (int)result;
}

void ff_jpeg2000_reinit(Jpeg2000Component *comp, Jpeg2000CodingStyle *coding)
{
    av_assert0(vive_j2k_component_finish((uintptr_t)comp, coding->nreslevels, 0));
}

void ff_jpeg2000_cleanup(Jpeg2000Component *comp, Jpeg2000CodingStyle *coding)
{
    av_assert0(vive_j2k_component_finish((uintptr_t)comp, coding->nreslevels, 1));
}

void ff_tag_tree_zero(Jpeg2000TgtNode *tree, int w, int h, int val)
{
    av_assert0(vive_j2k_clear_tree((uintptr_t)tree, w, h, val));
}

uint8_t ff_jpeg2000_sigctxno_lut[256][4];
uint8_t ff_jpeg2000_sgnctxno_lut[16][16], ff_jpeg2000_xorbit_lut[16][16];

static av_cold void jg_fill_tables(void)
{
    av_assert0(vive_j2k_context_tables((uint8_t *)ff_jpeg2000_sigctxno_lut, sizeof(ff_jpeg2000_sigctxno_lut),
                                       (uint8_t *)ff_jpeg2000_sgnctxno_lut, sizeof(ff_jpeg2000_sgnctxno_lut),
                                       (uint8_t *)ff_jpeg2000_xorbit_lut, sizeof(ff_jpeg2000_xorbit_lut)));
}

void av_cold ff_jpeg2000_init_tier1_luts(void)
{
    static AVOnce once = AV_ONCE_INIT;
    ff_thread_once(&once, jg_fill_tables);
}

void ff_jpeg2000_set_significance(Jpeg2000T1Context *t1, int x, int y, int negative)
{
    av_assert0(vive_j2k_set_significant((uint8_t *)t1->flags, sizeof(t1->flags),
                                        t1->stride, x, y, negative, HAVE_BIGENDIAN));
}

int ff_jpeg2000_ceildivpow2(int value, int shift)
{
    uint64_t out;
    av_assert0(vive_j2k_ceil_shift(value, shift, &out));
    return (int)out;
}

int ff_jpeg2000_ceildiv(int value, int64_t divisor)
{
    uint64_t out;
    av_assert0(vive_j2k_ceil_div(value, divisor, &out));
    return (int)out;
}

int ff_jpeg2000_getsigctxno(int flag, int bandno)
{
    uint64_t out;
    av_assert0(vive_j2k_lookup_significance((const uint8_t *)ff_jpeg2000_sigctxno_lut,
                                            sizeof(ff_jpeg2000_sigctxno_lut), flag, bandno, &out));
    return out;
}

int ff_jpeg2000_getrefctxno(int flag)
{
    uint64_t out;
    av_assert0(vive_j2k_refinement_context(flag, &out));
    return out;
}

int ff_jpeg2000_getsgnctxno(int flag, int *xorbit)
{
    uint64_t out, prediction;
    av_assert0(vive_j2k_lookup_sign((const uint8_t *)ff_jpeg2000_sgnctxno_lut, sizeof(ff_jpeg2000_sgnctxno_lut),
                                    (const uint8_t *)ff_jpeg2000_xorbit_lut, sizeof(ff_jpeg2000_xorbit_lut),
                                    flag, &out, &prediction));
    *xorbit = prediction;
    return out;
}

int ff_jpeg2000_needs_termination(int style, int passno)
{
    uint64_t out;
    av_assert0(vive_j2k_termination(style, passno, &out));
    return out;
}
#undef JG_PTR
