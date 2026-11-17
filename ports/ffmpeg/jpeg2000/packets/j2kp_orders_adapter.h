/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Packet progression in FFmpeg's registered JPEG 2000 decoder. */
#include "j2kp_orders_exports.h"

typedef struct J2KPacketWalk {
    Jpeg2000DecoderContext *s;
    Jpeg2000Tile *tile;
    int tile_part;
} J2KPacketWalk;

static inline J2KPacketWalk *j2kp_walk(uint64_t handle)
{
    return (J2KPacketWalk *)(uintptr_t)handle;
}

bool ff_j2kp_tile_bounds(uint64_t handle, uint64_t *x0, uint64_t *x1,
                        uint64_t *y0, uint64_t *y1)
{
    const Jpeg2000Tile *t = j2kp_walk(handle)->tile;
    *x0 = t->coord[0][0];
    *x1 = t->coord[0][1];
    *y0 = t->coord[1][0];
    *y1 = t->coord[1][1];
    return true;
}

bool ff_j2kp_component_grid(uint64_t handle, uint64_t c, uint64_t *levels,
                            uint64_t *dx, uint64_t *dy, uint64_t *ox, uint64_t *oy)
{
    const J2KPacketWalk *w = j2kp_walk(handle);
    const Jpeg2000Component *comp = &w->tile->comp[c];
    *levels = w->tile->codsty[c].nreslevels;
    *dx = w->s->cdx[c];
    *dy = w->s->cdy[c];
    *ox = comp->coord_o[0][0];
    *oy = comp->coord_o[1][0];
    return true;
}

bool ff_j2kp_resolution_grid(uint64_t handle, uint64_t c, uint64_t r,
                             uint64_t *pw, uint64_t *ph, uint64_t *nx, uint64_t *ny)
{
    const Jpeg2000ResLevel *level = &j2kp_walk(handle)->tile->comp[c].reslevel[r];
    *pw = level->log2_prec_width;
    *ph = level->log2_prec_height;
    *nx = level->num_precincts_x;
    *ny = level->num_precincts_y;
    return true;
}

bool ff_j2kp_poc(uint64_t handle, uint64_t index, uint64_t *rs, uint64_t *cs,
                 uint64_t *le, uint64_t *re, uint64_t *ce, uint64_t *order)
{
    const Jpeg2000POCEntry *e = &j2kp_walk(handle)->tile->poc.poc[index];
    *rs = e->RSpoc;
    *cs = e->CSpoc;
    *le = e->LYEpoc;
    *re = e->REpoc;
    *ce = e->CEpoc;
    *order = e->Ppoc;
    return true;
}

bool ff_j2kp_next_packet(uint64_t handle, uint64_t c, uint64_t r, uint64_t p,
                         uint64_t l, uint64_t band, uint64_t *status)
{
    J2KPacketWalk *w = j2kp_walk(handle);
    Jpeg2000Tile *t = w->tile;
    *status = (uint32_t)jpeg2000_decode_packet(w->s, t, &w->tile_part, &t->codsty[c],
                                              &t->comp[c].reslevel[r], p, l,
                                              t->qntsty[c].expn + band, t->qntsty[c].nguardbits);
    return true;
}

bool ff_j2kp_log_order(uint64_t handle, uint64_t order)
{
    static const char *const names[] = { "LRCP", "RLCP", "RPCL", "PCRL", "CPRL" };
    static const int levels[] = { AV_LOG_DEBUG, AV_LOG_DEBUG, AV_LOG_WARNING, AV_LOG_WARNING, AV_LOG_DEBUG };
    av_log(j2kp_walk(handle)->s->avctx, levels[order], "Progression order %s\n", names[order]);
    return true;
}

bool ff_j2kp_log_step(uint64_t handle, uint64_t order)
{
    avpriv_request_sample(j2kp_walk(handle)->s->avctx, "%s with large step",
                          order == JPEG2000_PGOD_CPRL ? "CPRL" : "PCRL");
    return true;
}

bool ff_j2kp_log_precinct(uint64_t handle, uint64_t x, uint64_t y, uint64_t nx, uint64_t ny)
{
    av_log(j2kp_walk(handle)->s->avctx, AV_LOG_WARNING, "prc %d %d outside limits %d %d\n",
           (int32_t)x, (int32_t)y, (int)nx, (int)ny);
    return true;
}

static int jpeg2000_decode_packets(Jpeg2000DecoderContext *s, Jpeg2000Tile *tile)
{
    J2KPacketWalk walk = { s, tile, 0 };
    uint64_t status, skip;

    s->bit_index = 8;
    if (!vive_j2kp_orders((uintptr_t)&walk, tile->poc.nb_poc, tile->codsty[0].nlayers,
                          s->ncomponents, tile->codsty[0].prog_order,
                          (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR_PATCHWELCOME,
                          &status, &skip))
        return AVERROR_INVALIDDATA;
    bytestream2_skip(&s->g, skip);
    return (int32_t)status;
}
