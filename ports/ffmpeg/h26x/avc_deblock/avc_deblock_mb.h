/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct AVCDeblockMB {
    const H264Context *h;
    H264SliceContext *sl;
    uint8_t *plane[3];
    unsigned stride[3];
    int x, y;
} AVCDeblockMB;

static inline AVCDeblockMB *vad_mb(uint64_t ctx)
{
    return (AVCDeblockMB *)(uintptr_t)ctx;
}

bool vad_mb_type(uint64_t ctx, uint64_t xy, uint64_t *kind, uint64_t *intra,
                 uint64_t *interlaced)
{
    const H264Context *h = vad_mb(ctx)->h;
    uint32_t type = h->cur_pic.mb_type[xy];
    *kind = type;
    *intra = !!IS_INTRA(type);
    *interlaced = !!IS_INTERLACED(type);
    return true;
}

bool vad_left(uint64_t ctx, uint64_t side, uint64_t *xy, uint64_t *kind,
              uint64_t *intra, uint64_t *interlaced, uint64_t *dct8)
{
    H264SliceContext *sl = vad_mb(ctx)->sl;
    uint32_t type = sl->left_type[LEFT(side)];
    *xy = sl->left_mb_xy[LEFT(side)];
    *kind = type;
    *intra = !!IS_INTRA(type);
    *interlaced = !!IS_INTERLACED(type);
    *dct8 = !!IS_8x8DCT(type);
    return true;
}

bool vad_cbp(uint64_t ctx, uint64_t xy, uint64_t *pattern)
{
    *pattern = vad_mb(ctx)->h->cbp_table[xy];
    return true;
}

bool vad_coeff(uint64_t ctx, uint64_t xy, uint64_t at, uint64_t *nnz)
{
    *nnz = vad_mb(ctx)->h->non_zero_count[xy][at];
    return true;
}

bool vad_quants(uint64_t ctx, uint64_t xy, uint64_t *y, uint64_t *cb, uint64_t *cr)
{
    const H264Context *h = vad_mb(ctx)->h;
    int qp = h->cur_pic.qscale_table[xy];
    *y = qp;
    *cb = get_chroma_qp(h->ps.pps, 0, qp);
    *cr = get_chroma_qp(h->ps.pps, 1, qp);
    return true;
}

bool vad_mbaff(uint64_t ctx, uint64_t plane, uint64_t row, uint64_t scale, uint64_t packed,
               uint64_t qp, uint64_t a, uint64_t b, uint64_t chroma)
{
    AVCDeblockMB *mb = vad_mb(ctx);
    int16_t strength[4] = { (int16_t)packed, (int16_t)(packed >> 16),
                            (int16_t)(packed >> 32), (int16_t)(packed >> 48) };
    uint8_t *pix = mb->plane[plane] + row * mb->stride[plane];
    int stride = scale * mb->stride[plane];
    if (chroma)
        filter_mb_mbaff_edgecv(mb->h, pix, stride, strength, 1, qp, a, b, 1);
    else
        filter_mb_mbaff_edgev(mb->h, pix, stride, strength, 1, qp, a, b, 1);
    return true;
}

bool vad_direction(uint64_t ctx, uint64_t xy, uint64_t kind, uint64_t limit, uint64_t first,
                   uint64_t a, uint64_t b, uint64_t chroma, uint64_t direction)
{
    AVCDeblockMB *mb = vad_mb(ctx);
    filter_mb_dir(mb->h, mb->sl, mb->x, mb->y, mb->plane[0], mb->plane[1], mb->plane[2],
                  mb->stride[0], mb->stride[1], xy, kind, limit, first, a, b, chroma, direction);
    return true;
}

static void ff_vive_avc_mb(const H264Context *h, H264SliceContext *sl, int x, int y,
                           uint8_t *luma, uint8_t *cb, uint8_t *cr,
                           unsigned linesize, unsigned uvlinesize)
{
    AVCDeblockMB mb = { h, sl, { luma, cb, cr }, { linesize, uvlinesize, uvlinesize }, x, y };
    vive_avc_deblock_mb(sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache), (uintptr_t)&mb,
                        x, y, h->mb_stride, h->ps.sps->bit_depth_luma, sl->slice_alpha_c0_offset,
                        sl->slice_beta_offset, CHROMA(h), !!(CONFIG_GRAY && (h->flags & AV_CODEC_FLAG_GRAY)),
                        !!FRAME_MBAFF(h), !!MB_FIELD(sl), h->ps.pps->cabac);
}
