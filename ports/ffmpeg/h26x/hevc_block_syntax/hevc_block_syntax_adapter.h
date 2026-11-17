/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_BLOCK_SYNTAX_LOCAL
#include VIVE_HEVC_BLOCK_SYNTAX_LOCAL
#else
#include "hevc_block_syntax.h"
#endif

#define HEVC_SAO_READ(name, decoder)                                           \
bool ff_vive_hsao_##name(uint64_t job, uint64_t *result)                       \
{                                                                             \
    *result = ff_hevc_sao_##decoder##_decode((HEVCLocalContext *)(uintptr_t)job); \
    return true;                                                              \
}
HEVC_SAO_READ(merge, merge_flag)
HEVC_SAO_READ(kind, type_idx)
HEVC_SAO_READ(sign, offset_sign)
HEVC_SAO_READ(position, band_position)
HEVC_SAO_READ(class, eo_class)
#undef HEVC_SAO_READ

bool ff_vive_hsao_abs(uint64_t job, uint64_t depth, uint64_t *result)
{
    *result = ff_hevc_sao_offset_abs_decode((HEVCLocalContext *)(uintptr_t)job, depth);
    return true;
}

static void ff_vive_hsao_params(HEVCLocalContext *lc, const HEVCLayerContext *l,
                               const HEVCPPS *pps, const HEVCSPS *sps, int rx, int ry)
{
    SAOParams *dst = l->sao + ry * sps->ctb_width + rx;
    /* The row decoder has already applied the picture, slice and tile boundaries. */
    SAOParams *left = lc->ctb_left_flag ? dst - 1 : NULL;
    SAOParams *up = lc->ctb_up_flag ? dst - sps->ctb_width : NULL;
    const uint8_t *flags = lc->parent->sh.slice_sample_adaptive_offset_flag;
    av_assert0(vive_hevc_sao_params((uintptr_t)lc, (uint8_t *)dst, sizeof(*dst),
               (const uint8_t *)left, left ? sizeof(*left) : 0,
               (const uint8_t *)up, up ? sizeof(*up) : 0,
               flags, 3, sps->chroma_format_idc, sps->bit_depth, pps->log2_sao_offset_scale_luma,
               pps->log2_sao_offset_scale_chroma, HAVE_BIGENDIAN, offsetof(SAOParams, offset_abs),
               offsetof(SAOParams, offset_sign), offsetof(SAOParams, band_position),
               offsetof(SAOParams, eo_class), offsetof(SAOParams, offset_val), offsetof(SAOParams, type_idx)));
}

typedef struct FFVivePCMBlock {
    HEVCLocalContext *lc;
    const HEVCLayerContext *layer;
    const HEVCPPS *pps;
    int x, y, log_size;
    GetBitContext reader;
    const uint8_t *pcm;
} FFVivePCMBlock;

static FFVivePCMBlock *ff_vive_pcm_block(uint64_t job)
{
    return (FFVivePCMBlock *)(uintptr_t)job;
}

bool ff_vive_hpcm_take(uint64_t job, uint64_t count)
{
    FFVivePCMBlock *b = ff_vive_pcm_block(job);
    b->pcm = skip_bytes(&b->lc->cc, count);
    return true;
}

bool ff_vive_hpcm_boundary(uint64_t job)
{
    FFVivePCMBlock *b = ff_vive_pcm_block(job);
    ff_hevc_deblocking_boundary_strengths(b->lc, b->layer, b->pps, b->x, b->y, b->log_size);
    return true;
}

bool ff_vive_hpcm_open(uint64_t job, uint64_t bits, uint64_t *status)
{
    FFVivePCMBlock *b = ff_vive_pcm_block(job);
    *status = (int64_t)init_get_bits(&b->reader, b->pcm, bits);
    return true;
}

bool ff_vive_hpcm_plane(uint64_t job, uint64_t plane, uint64_t x, uint64_t y,
                        uint64_t width, uint64_t height, uint64_t depth)
{
    FFVivePCMBlock *b = ff_vive_pcm_block(job);
    const HEVCContext *s = b->lc->parent;
    AVFrame *frame = s->cur_frame->f;
    ptrdiff_t stride = frame->linesize[plane];
    uint8_t *dst = frame->data[plane] + (ptrdiff_t)y * stride + (x << b->pps->sps->pixel_shift);
    s->hevcdsp.put_pcm(dst, stride, width, height, &b->reader, depth);
    return true;
}

bool ff_vive_hpcm_mark(uint64_t job, uint64_t at, uint64_t count)
{
    return vive_hevc_mark_span((uint8_t *)(uintptr_t)job + at, count);
}

static int ff_vive_hpcm_block(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                              const HEVCPPS *pps, int x, int y, int log_size)
{
    const HEVCSPS *sps = pps->sps;
    FFVivePCMBlock block = { .lc=lc, .layer=layer, .pps=pps, .x=x, .y=y, .log_size=log_size };
    uint64_t status;
    av_assert0(vive_hevc_pcm_block((uintptr_t)&block, x, y, log_size, sps->chroma_format_idc,
               sps->hshift[1], sps->vshift[1], sps->hshift[2], sps->vshift[2],
               sps->pcm.bit_depth, sps->pcm.bit_depth_chroma,
               lc->parent->sh.disable_deblocking_filter_flag, &status));
    return status;
}
