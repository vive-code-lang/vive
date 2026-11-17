/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_CAVLC_INTER_LOCAL
#include VIVE_AVC_CAVLC_INTER_LOCAL
#else
#include <vive_avc_cavlc_inter.h>
#endif
#include "bit_context.h"

typedef struct AVCCavlcInter {
    const H264Context *h;
    H264SliceContext *sl;
    unsigned *mb_type;
} AVCCavlcInter;

static inline AVCCavlcInter *vaci_job(uint64_t ctx)
{
    return (AVCCavlcInter *)(uintptr_t)ctx;
}

bool vaci_save_sub(uint64_t ctx, uint64_t part, uint64_t mode)
{
    vaci_job(ctx)->sl->sub_mb_type[part] = mode;
    return true;
}

bool vaci_sub_types(uint64_t ctx, uint64_t *flags)
{
    const uint16_t *modes = vaci_job(ctx)->sl->sub_mb_type;
    *flags = modes[0] | ((uint64_t)modes[1] << 16) | ((uint64_t)modes[2] << 32) |
             ((uint64_t)modes[3] << 48);
    return true;
}

bool vaci_direct(uint64_t ctx, uint64_t input, uint64_t *updated)
{
    AVCCavlcInter *p = vaci_job(ctx);
    int mode = input;
    ff_h264_pred_direct_motion(p->h, p->sl, &mode);
    *p->mb_type = mode;
    *updated = (uint32_t)mode;
    return true;
}

bool vaci_invalid_sub(uint64_t ctx, uint64_t pos, uint64_t code, uint64_t is_b)
{
    AVCCavlcInter *p = vaci_job(ctx);
    ff_vive_h26x_at(&p->sl->gb, pos);
    av_log(p->h->avctx, AV_LOG_ERROR, "%c sub_mb_type %u out of range at %d %d\n", is_b ? 'B' : 'P',
           (unsigned)code, p->sl->mb_x, p->sl->mb_y);
    return true;
}

bool vaci_invalid_ref(uint64_t ctx, uint64_t pos, uint64_t code)
{
    AVCCavlcInter *p = vaci_job(ctx);
    ff_vive_h26x_at(&p->sl->gb, pos);
    av_log(p->h->avctx, AV_LOG_ERROR, "ref %u overflow\n", (unsigned)code);
    return true;
}

bool vaci_set_refs(uint64_t ctx, uint64_t list, uint64_t at,
                   uint64_t width, uint64_t height, uint64_t value)
{
    H264SliceContext *sl = vaci_job(ctx)->sl;
    return vive_cavlc_ref_rectangle((uint8_t *)sl->ref_cache[list], sizeof(sl->ref_cache[list]),
                                    at, width, height, value, 0);
}

bool vaci_ref_at(uint64_t ctx, uint64_t list, uint64_t at, uint64_t *reference)
{
    *reference = vaci_job(ctx)->sl->ref_cache[list][at];
    return true;
}

bool vaci_set_vectors(uint64_t ctx, uint64_t list, uint64_t at, uint64_t width, uint64_t height,
                      uint64_t x, uint64_t y)
{
    H264SliceContext *sl = vaci_job(ctx)->sl;
    return vive_cavlc_mv_rectangle((uint8_t *)sl->mv_cache[list], sizeof(sl->mv_cache[list]),
                                   at, width, height, x, y, HAVE_BIGENDIAN);
}

bool vaci_predict(uint64_t ctx, uint64_t list, uint64_t index, uint64_t width, uint64_t reference,
                  uint64_t kind, uint64_t *x, uint64_t *y)
{
    AVCCavlcInter *p = vaci_job(ctx);
    int mx, my;
    if (kind == 1)
        pred_16x8_motion(p->h, p->sl, index, list, (int)reference, &mx, &my);
    else if (kind == 2)
        pred_8x16_motion(p->h, p->sl, index, list, (int)reference, &mx, &my);
    else
        pred_motion(p->h, p->sl, index, width, list, (int)reference, &mx, &my);
    *x = (uint32_t)mx;
    *y = (uint32_t)my;
    return true;
}

static int ff_vive_cavlc_inter(const H264Context *h, H264SliceContext *sl, int partition_count,
                               unsigned *mb_type, int *dct8x8_allowed)
{
    AVCCavlcInter p = { h, sl, mb_type };
    FFViveH26xBits bits = ff_vive_h26x_bits(&sl->gb);
    uint64_t pos, mode, allowed;
    if (!vive_avc_cavlc_inter(bits.data, bits.bytes, (uintptr_t)&p, bits.pos, bits.limit,
                              partition_count, *mb_type, *dct8x8_allowed, sl->list_count,
                              sl->ref_count[0], sl->ref_count[1], MB_MBAFF(sl),
                              sl->slice_type_nos == AV_PICTURE_TYPE_B,
                              h->ps.sps->direct_8x8_inference_flag, &pos, &mode, &allowed))
        return -1;
    ff_vive_h26x_at(&sl->gb, pos);
    *mb_type = mode;
    *dct8x8_allowed = allowed;
    return 0;
}
