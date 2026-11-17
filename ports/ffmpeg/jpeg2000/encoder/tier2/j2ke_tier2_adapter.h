/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Adapted from the FFmpeg JPEG 2000 encoder, copyright (c) 2007 Kamil Nowosad. */
#include "j2ke_tier2.h"

typedef struct J2kePacketWriter {
    Jpeg2000EncoderContext *s;
    Jpeg2000Tile *tile;
    int layers;
} J2kePacketWriter;

bool ff_j2ke_precinct(uint64_t resolution, uint64_t band, uint64_t index,
                      uint64_t *region, uint64_t *count, uint64_t *present)
{
    Jpeg2000Band *b = &((Jpeg2000ResLevel *)(uintptr_t)resolution)->band[band];
    Jpeg2000Prec *p = b->prec + index;
    *region = (uintptr_t)p;
    *count = p->nb_codeblocks_height * p->nb_codeblocks_width;
    *present = b->coord[0][0] < b->coord[0][1] && b->coord[1][0] < b->coord[1][1];
    return true;
}

bool ff_j2ke_reset_trees(uint64_t region)
{
    Jpeg2000Prec *p = (Jpeg2000Prec *)(uintptr_t)region;
    ff_tag_tree_zero(p->zerobits, p->nb_codeblocks_width, p->nb_codeblocks_height, 99);
    ff_tag_tree_zero(p->cblkincl, p->nb_codeblocks_width, p->nb_codeblocks_height, 99);
    return true;
}

bool ff_j2ke_block_at(uint64_t region, uint64_t i, uint64_t *block,
                      uint64_t *inclusion, uint64_t *zeroes)
{
    Jpeg2000Prec *p = (Jpeg2000Prec *)(uintptr_t)region;
    *block = (uintptr_t)(p->cblk+i);
    *inclusion = (uintptr_t)(p->cblkincl+i);
    *zeroes = (uintptr_t)(p->zerobits+i);
    return true;
}

bool ff_j2ke_block_state(uint64_t block, uint64_t *included, uint64_t *bits, uint64_t *nonzero)
{
    Jpeg2000Cblk *c = (Jpeg2000Cblk *)(uintptr_t)block;
    *included = c->incl;
    *bits = c->lblock;
    *nonzero = c->nonzerobits;
    return true;
}

bool ff_j2ke_set_block(uint64_t block, uint64_t included, uint64_t bits)
{
    Jpeg2000Cblk *c = (Jpeg2000Cblk *)(uintptr_t)block;
    c->incl = included;
    c->lblock = bits;
    return true;
}

bool ff_j2ke_layer_info(uint64_t block, uint64_t layer, uint64_t *passes,
                        uint64_t *cumulative, uint64_t *size, uint64_t *address)
{
    const Jpeg2000Layer *l = &((Jpeg2000Cblk *)(uintptr_t)block)->layers[layer];
    *passes = l->npasses;
    *cumulative = l->cum_passes;
    *size = l->data_len;
    *address = (uintptr_t)l->data_start;
    return true;
}

bool ff_j2ke_flush_info(uint64_t block, uint64_t pass, uint64_t *size, uint64_t *address)
{
    const Jpeg2000Pass *p = &((Jpeg2000Cblk *)(uintptr_t)block)->passes[pass];
    *size = p->flushed_len;
    *address = (uintptr_t)p->flushed;
    return true;
}

bool ff_j2ke_node_info(uint64_t node, uint64_t *parent, uint64_t *value,
                       uint64_t *low, uint64_t *visited)
{
    const Jpeg2000TgtNode *n = (Jpeg2000TgtNode *)(uintptr_t)node;
    *parent = (uintptr_t)n->parent;
    *value = n->val;
    *low = n->temp_val;
    *visited = n->vis;
    return true;
}

bool ff_j2ke_set_value(uint64_t node, uint64_t value)
{
    ((Jpeg2000TgtNode *)(uintptr_t)node)->val = value;
    return true;
}

bool ff_j2ke_set_low(uint64_t node, uint64_t value, uint64_t visited)
{
    Jpeg2000TgtNode *n = (Jpeg2000TgtNode *)(uintptr_t)node;
    n->temp_val = value;
    n->vis = visited;
    return true;
}

bool ff_j2ke_copy_payload(uint8_t *out, size_t extent, uint64_t at, uint64_t address, uint64_t count)
{
    if (at > extent || count > extent-at)
        return false;
    memcpy(out+at, (const void *)(uintptr_t)address, count);
    return true;
}

bool ff_j2ke_grid(uint64_t job, uint64_t c, uint64_t r, uint64_t *nx, uint64_t *ny,
                  uint64_t *logw, uint64_t *logh, uint64_t *ox, uint64_t *oy)
{
    Jpeg2000Component *component = &((J2kePacketWriter *)(uintptr_t)job)->tile->comp[c];
    Jpeg2000ResLevel *level = &component->reslevel[r];
    *nx = level->num_precincts_x;
    *ny = level->num_precincts_y;
    *logw = level->log2_prec_width;
    *logh = level->log2_prec_height;
    *ox = component->coord_o[0][0];
    *oy = component->coord_o[1][0];
    return true;
}

bool ff_j2ke_outside(uint64_t job, uint64_t x, uint64_t y, uint64_t nx, uint64_t ny)
{
    J2kePacketWriter *writer = (J2kePacketWriter *)(uintptr_t)job;
    av_log(writer->s->avctx, AV_LOG_WARNING, "prc %d %d outside limits %d %d\n",
           (int)x, (int)y, (int)nx, (int)ny);
    return true;
}

bool ff_j2ke_emit(uint64_t job, uint64_t c, uint64_t r, uint64_t exp_offset,
                  uint64_t prec, uint64_t layer, uint64_t sequence, uint64_t *status)
{
    J2kePacketWriter *writer = (J2kePacketWriter *)(uintptr_t)job;
    Jpeg2000EncoderContext *s = writer->s;
    Jpeg2000ResLevel *level = &writer->tile->comp[c].reslevel[r];
    uint8_t path[30 * sizeof(uint64_t)];
    /* ff_alloc_packet supplies readable/writable padding past the nominal end.
     * The stock packet writer checks the nominal size only between codeblocks. */
    ptrdiff_t remaining = s->buf_end - s->buf;
    size_t extent = remaining + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t used, bits;
    if (!vive_j2ke_packet((uintptr_t)level, s->buf, extent, path, sizeof(path),
                           s->qntsty.expn+exp_offset, level->nbands, level->nbands,
                           prec, layer, writer->layers, s->qntsty.nguardbits, sequence,
                           s->sop, s->eph, FFMAX(remaining, 0), &used, &bits, status))
        return false;
    s->buf += used;
    s->bit_index = bits;
    return true;
}

static int encode_packets(Jpeg2000EncoderContext *s, Jpeg2000Tile *tile, int tileno, int nlayers)
{
    J2kePacketWriter job = { s, tile, nlayers };
    uint64_t status;
    av_log(s->avctx, AV_LOG_DEBUG, "tier2\n");
    if (!vive_j2ke_packets((uintptr_t)&job, nlayers, s->codsty.nreslevels, s->ncomponents,
                           s->prog, tileno, s->numXtiles, s->tile_width, s->tile_height,
                           s->width, s->height, s->chroma_shift[0], s->chroma_shift[1], &status))
        return -1;
    if (status == 2) {
        avpriv_request_sample(s->avctx, "%s with large step",
                              s->prog == JPEG2000_PGOD_PCRL ? "PCRL" : "CPRL");
        return AVERROR_PATCHWELCOME;
    }
    if (status)
        return -1;
    av_log(s->avctx, AV_LOG_DEBUG, "after tier2\n");
    return 0;
}
