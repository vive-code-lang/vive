/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "j2ke.h"

bool ff_vive_j2ke_resolution(uint64_t tile, uint64_t c, uint64_t r, uint64_t *res,
                             uint64_t *precincts, uint64_t *bands)
{
    Jpeg2000ResLevel *level = &((Jpeg2000Tile *)(uintptr_t)tile)->comp[c].reslevel[r];
    *res = (uintptr_t)level;
    *precincts = level->num_precincts_x * level->num_precincts_y;
    *bands = level->nbands;
    return true;
}

bool ff_vive_j2ke_precinct(uint64_t res, uint64_t b, uint64_t p,
                           uint64_t *prec, uint64_t *blocks, uint64_t *step)
{
    const Jpeg2000Band *band = &((Jpeg2000ResLevel *)(uintptr_t)res)->band[b];
    Jpeg2000Prec *part = &band->prec[p];
    *prec = (uintptr_t)part;
    *blocks = part->nb_codeblocks_width * part->nb_codeblocks_height;
    *step = band->i_stepsize;
    return true;
}

bool ff_vive_j2ke_cblk(uint64_t prec, uint64_t k, uint64_t *block,
                       uint64_t *passes, uint64_t *included)
{
    Jpeg2000Cblk *c = &((Jpeg2000Prec *)(uintptr_t)prec)->cblk[k];
    *block = (uintptr_t)c;
    *passes = c->npasses;
    *included = c->ninclpasses;
    return true;
}

bool ff_vive_j2ke_pass(uint64_t block, uint64_t k, uint64_t *len, uint64_t *disto)
{
    const Jpeg2000Pass *p = &((Jpeg2000Cblk *)(uintptr_t)block)->passes[k];
    *len = p->rate;
    *disto = p->disto;
    return true;
}

bool ff_vive_j2ke_layer(uint64_t block, uint64_t k, uint64_t n, uint64_t first,
                        uint64_t start, uint64_t bytes, uint64_t disto, uint64_t final,
                        uint64_t truncate)
{
    Jpeg2000Cblk *c = (void *)(uintptr_t)block;
    Jpeg2000Layer *layer = &c->layers[k];
    if (final || !k)
        c->ninclpasses = final ? n : 0;
    layer->npasses = n - first;
    layer->cum_passes = n;
    if (truncate || layer->npasses)
        layer->data_start = c->data + start;
    if (!truncate || n)
        layer->data_len = bytes;
    if (!truncate)
        layer->disto = (int64_t)disto;
    return true;
}

bool ff_vive_j2ke_budget(uint64_t handle, uint64_t tile, uint64_t level,
                         uint64_t *limited, uint64_t *bytes)
{
    Jpeg2000EncoderContext *s = (void *)(uintptr_t)handle;
    *limited = s->layer_rates[level] != 0;
    *bytes = ceil(((Jpeg2000Tile *)(uintptr_t)tile)->layer_rates[level]);
    return true;
}

bool ff_vive_j2ke_trial(uint64_t handle, uint64_t tile, uint64_t index,
                        uint64_t layers, uint64_t *len, uint64_t *failed)
{
    Jpeg2000EncoderContext *s = (void *)(uintptr_t)handle;
    uint8_t *start = s->buf;
    int rc = encode_packets(s, (void *)(uintptr_t)tile, index, layers);
    *len = s->buf - start;
    *failed = rc < 0;
    memset(start, 0, *len);
    s->buf = start;
    return true;
}

bool ff_vive_j2ke_rescale(uint64_t v, uint64_t num, uint64_t den, uint64_t *result)
{
    *result = av_rescale((int64_t)v, num, den);
    return true;
}

static void j2ke_rates(Jpeg2000EncoderContext *s, Jpeg2000Tile *tile)
{
    av_assert0(vive_j2ke_rates((uintptr_t)s, (uintptr_t)tile, tile - s->tile,
                              s->ncomponents, s->codsty.nreslevels, s->nlayers,
                              s->compression_rate_enc, s->lambda, s->codsty.transform == FF_DWT53,
                              (const uint8_t *)dwt_norms, sizeof(dwt_norms), HAVE_BIGENDIAN));
}
