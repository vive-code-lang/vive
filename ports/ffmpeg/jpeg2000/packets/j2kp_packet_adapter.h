/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "j2kp_segment_adapter.h"

typedef struct J2KPPacket {
    Jpeg2000DecoderContext *s;
    Jpeg2000Tile *tile;
    const Jpeg2000CodingStyle *style;
    Jpeg2000ResLevel *resolution;
    int precinct;
    const uint8_t *expn;
} J2KPPacket;

static J2KPPacket *j2kp_packet(uint64_t handle)
{
    return (J2KPPacket *)(uintptr_t)handle;
}

static GetByteContext *j2kp_stream(Jpeg2000Tile *tile, unsigned table, unsigned index)
{
    if (table == 0)
        return &tile->tile_part[index].tpg;
    if (table == 1)
        return &tile->tile_part[index].header_tpg;
    return &tile->packed_headers_stream;
}

bool ff_j2kp_load_stream(uint64_t handle, uint64_t table, uint64_t index, uint64_t *left, uint64_t *indexbits)
{
    J2KPPacket *p = j2kp_packet(handle);
    p->s->g = *j2kp_stream(p->tile, table, index);
    *left = bytestream2_get_bytes_left(&p->s->g);
    *indexbits = p->s->bit_index;
    return true;
}

bool ff_j2kp_store_stream(uint64_t handle, uint64_t table, uint64_t index)
{
    J2KPPacket *p = j2kp_packet(handle);
    *j2kp_stream(p->tile, table, index) = p->s->g;
    return true;
}

bool ff_j2kp_peek_marker(uint64_t handle, uint64_t *two, uint64_t *four)
{
    GetByteContext *g = &j2kp_packet(handle)->s->g;
    *two = bytestream2_peek_be16(g);
    *four = bytestream2_peek_be32(g);
    return true;
}

bool ff_j2kp_advance(uint64_t handle, uint64_t count)
{
    bytestream2_skip(&j2kp_packet(handle)->s->g, count);
    return true;
}

bool ff_j2kp_set_layer(uint64_t handle, uint64_t layer)
{
    J2KPPacket *p = j2kp_packet(handle);
    p->resolution->band[0].prec[p->precinct].decoded_layers = layer;
    return true;
}

bool ff_j2kp_band(uint64_t handle, uint64_t number, uint64_t *precinct, uint64_t *width,
                  uint64_t *height, uint64_t *across, uint64_t *down, uint64_t *expn)
{
    J2KPPacket *p = j2kp_packet(handle);
    Jpeg2000Band *b = &p->resolution->band[number];
    Jpeg2000Prec *prec = &b->prec[p->precinct];
    *precinct = (uintptr_t)prec;
    *width = b->coord[0][1] - b->coord[0][0];
    *height = b->coord[1][1] - b->coord[1][0];
    *across = prec->nb_codeblocks_width;
    *down = prec->nb_codeblocks_height;
    *expn = p->expn[number];
    return true;
}

bool ff_j2kp_block(uint64_t precinct, uint64_t i, uint64_t *block, uint64_t *incl, uint64_t *tree, uint64_t *zero)
{
    Jpeg2000Prec *prec = (Jpeg2000Prec *)(uintptr_t)precinct;
    *block = (uintptr_t)&prec->cblk[i];
    *incl = prec->cblk[i].incl;
    *tree = prec->cblkincl ? (uintptr_t)&prec->cblkincl[i] : 0;
    *zero = prec->zerobits ? (uintptr_t)&prec->zerobits[i] : 0;
    return true;
}

bool ff_j2kp_read_tree(uint64_t handle, uint64_t tree, uint64_t threshold, uint64_t *value)
{
    *value = (uint32_t)tag_tree_decode(j2kp_packet(handle)->s, (Jpeg2000TgtNode *)(uintptr_t)tree, threshold);
    return true;
}

bool ff_j2kp_init_block(uint64_t block, uint64_t modes, uint64_t placeholder)
{
    Jpeg2000Cblk *b = (Jpeg2000Cblk *)(uintptr_t)block;
    b->modes = modes;
    if (placeholder)
        b->ht_plhd = HT_PLHD_ON;
    return true;
}

bool ff_j2kp_include_block(uint64_t block, uint64_t significant, uint64_t planes)
{
    Jpeg2000Cblk *b = (Jpeg2000Cblk *)(uintptr_t)block;
    b->incl = 1;
    b->nonzerobits = significant;
    b->zbp = planes;
    b->lblock = 3;
    return true;
}

bool ff_j2kp_bit(uint64_t handle, uint64_t *value)
{
    *value = get_bits(j2kp_packet(handle)->s, 1);
    return true;
}

bool ff_j2kp_flush(uint64_t handle)
{
    jpeg2000_flush(j2kp_packet(handle)->s);
    return true;
}

bool ff_j2kp_block_segments(uint64_t handle, uint64_t block, uint64_t *status)
{
    J2KPPacket *p = j2kp_packet(handle);
    *status = (uint32_t)j2kp_segments(p->s, (Jpeg2000Cblk *)(uintptr_t)block, p->style);
    return true;
}

bool ff_j2kp_block_payload(uint64_t handle, uint64_t block, uint64_t *status)
{
    *status = (uint32_t)j2kp_payload(j2kp_packet(handle)->s, (Jpeg2000Cblk *)(uintptr_t)block);
    return true;
}

bool ff_j2kp_report(uint64_t handle, uint64_t what, uint64_t arg)
{
    AVCodecContext *avctx = j2kp_packet(handle)->s->avctx;
    switch (what) {
    case 0: av_log(avctx, AV_LOG_WARNING, "Packet header bytes in PPM marker segment is too short.\n"); break;
    case 1: av_log(avctx, AV_LOG_ERROR, "SOP marker not found. instead %X\n", (unsigned)arg); break;
    case 2: av_log(avctx, AV_LOG_ERROR, "EPH marker not found. instead %X\n", (unsigned)arg); break;
    case 3: av_log(avctx, AV_LOG_ERROR, "nonzerobits %d invalid or unsupported\n", (int32_t)arg); break;
    }
    return true;
}

static int jpeg2000_decode_packet(Jpeg2000DecoderContext *s, Jpeg2000Tile *tile, int *tp_index,
                                  const Jpeg2000CodingStyle *style, Jpeg2000ResLevel *resolution,
                                  int precinct, int layer, const uint8_t *expn, int guards)
{
    J2KPPacket p = { s, tile, style, resolution, precinct, expn };
    uint64_t status, selected;
    av_assert0(vive_j2kp_packet((uintptr_t)&p, *tp_index, FF_ARRAY_ELEMS(tile->tile_part)-1,
                                resolution->band[0].prec[precinct].decoded_layers, layer, resolution->nbands,
                                style->csty, style->cblk_style, guards, tile->comp->roi_shift,
                                s->has_ppm, tile->has_ppt, (uint32_t)AVERROR_INVALIDDATA, &status, &selected));
    *tp_index = selected;
    return (int32_t)status;
}
