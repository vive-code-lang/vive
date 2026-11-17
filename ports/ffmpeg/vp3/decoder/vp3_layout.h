/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP3/VP4, Copyright (C) 2003-2004 the FFmpeg project, 2019 Peter Ross. */
#include "vp3_decoder_adapter.h"
#define VP3_RW(field) (uint8_t *)(field), sizeof(field)
#define VP3_RO(field) (const uint8_t *)(field), sizeof(field)
#define VP3_FRAGS(s) (uint8_t *)(s)->all_fragments, (size_t)(s)->fragment_count * sizeof(Vp3Fragment)
#define VP3_MAP(s) (uint8_t *)(s)->superblock_fragments, (size_t)(s)->superblock_count * 16 * sizeof(int)
#define VP3_INPUT(gb) (gb)->buffer, ((gb)->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE

static int init_block_mapping(Vp3DecodeContext *s)
{
    return vive_vp3_fragment_map(VP3_MAP(s), s->y_superblock_width, s->y_superblock_height,
                                 s->c_superblock_width, s->c_superblock_height, s->fragment_width[0],
                                 s->fragment_height[0], s->fragment_width[1], s->fragment_height[1],
                                 s->fragment_start[1], s->fragment_start[2], HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}

static void init_dequantizer(Vp3DecodeContext *s, int qpi)
{
    av_assert0(vive_vp3_dequantizer(qpi, s->qps[qpi], s->version, HAVE_BIGENDIAN,
                                   VP3_RO(s->coded_ac_scale_factor), VP3_RO(s->coded_dc_scale_factor),
                                   VP3_RO(s->qr_count), VP3_RO(s->qr_size), VP3_RO(s->qr_base),
                                   VP3_RO(s->base_matrix), VP3_RO(s->idct_permutation), VP3_RW(s->qmat)));
}
