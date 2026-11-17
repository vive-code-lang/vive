/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avc_mb.h>

typedef struct AvcMacroblock {
    const H264Context *h;
    H264SliceContext *sl;
    uint8_t *dest[3];
    int stride[3];
    uint8_t *output[3], *scratch[3];
    int sampling;
    const int *offset;
} AvcMacroblock;

static AvcMacroblock *mb_call(uint64_t job) { return (AvcMacroblock *)(uintptr_t)job; }

bool vv_amb_place(uint64_t job, uint64_t plane, uint64_t offset)
{
    AvcMacroblock *j = mb_call(job);
    j->dest[plane] = j->h->cur_pic.f->data[plane] + (int64_t)offset;
    return true;
}

bool vv_amb_prefetch(uint64_t job, uint64_t plane, uint64_t offset, uint64_t stride,
                     uint64_t count, uint64_t sibling)
{
    AvcMacroblock *j = mb_call(job);
    ptrdiff_t step = sibling ? j->dest[2] - j->dest[1] : (int64_t)stride;
    j->h->vdsp.prefetch(j->dest[plane] + (int64_t)offset, step, count);
    return true;
}

bool vv_amb_strides(uint64_t job, uint64_t line, uint64_t uv, uint64_t offset)
{
    AvcMacroblock *j = mb_call(job);
    j->stride[0] = j->sl->mb_linesize = line;
    j->stride[1] = j->stride[2] = j->sl->mb_uvlinesize = uv;
    j->offset = j->h->block_offset + offset;
    return true;
}

bool vv_amb_list_count(uint64_t job, uint64_t count)
{
    AvcMacroblock *j = mb_call(job);
    j->h->list_counts[j->sl->mb_xy] = count;
    return true;
}

bool vv_amb_filter(uint64_t job, uint64_t exchange, uint64_t c444, uint64_t simple)
{
    AvcMacroblock *j = mb_call(job);
    xchg_mb_border(j->h, j->sl, j->dest[0], j->dest[1], j->dest[2], j->stride[0],
                   j->stride[1], exchange, c444, simple, j->h->pixel_shift);
    return true;
}

bool vv_amb_predict_plane(uint64_t job, uint64_t p, uint64_t kind, uint64_t simple, uint64_t bypass)
{
    AvcMacroblock *j = mb_call(job);
    hl_decode_mb_predict_luma(j->h, j->sl, kind, simple, bypass, j->h->pixel_shift,
                              j->offset, j->stride[p], j->dest[p], p);
    return true;
}

bool vv_amb_inverse_plane(uint64_t job, uint64_t p, uint64_t kind, uint64_t simple, uint64_t bypass)
{
    AvcMacroblock *j = mb_call(job);
    hl_decode_mb_idct_luma(j->h, j->sl, kind, simple, bypass, j->h->pixel_shift,
                           j->offset, j->stride[p], j->dest[p], p);
    return true;
}

bool vv_amb_chroma_pred(uint64_t job, uint64_t p, uint64_t add)
{
    AvcMacroblock *j = mb_call(job);
    const H264PredContext *pred = &j->h->hpc;
    if (add)
        pred->pred8x8_add[j->sl->chroma_pred_mode](j->dest[p], j->offset + 16*p,
                      j->sl->mb + ((p*256) << j->h->pixel_shift), j->stride[p]);
    else
        pred->pred8x8[j->sl->chroma_pred_mode](j->dest[p], j->stride[p]);
    return true;
}

bool vv_amb_chroma_clear(uint64_t job, uint64_t p, uint64_t sample, uint64_t block)
{
    AvcMacroblock *j = mb_call(job);
    j->h->h264dsp.add_pixels4_clear(j->dest[p] + j->offset[block],
                                     j->sl->mb + ((sample*16) << j->h->pixel_shift), j->stride[p]);
    return true;
}

bool vv_amb_chroma_dc(uint64_t job, uint64_t p, uint64_t bank, uint64_t qp)
{
    AvcMacroblock *j = mb_call(job);
    j->h->h264dsp.chroma_dc_dequant_idct(j->sl->mb + ((p*256) << j->h->pixel_shift),
                                          j->h->ps.pps->dequant4_coeff[bank][qp][0]);
    return true;
}

bool vv_amb_chroma_add(uint64_t job)
{
    AvcMacroblock *j = mb_call(job);
    j->h->h264dsp.idct_add8(j->dest+1, j->offset, j->sl->mb, j->stride[1], j->sl->non_zero_count_cache);
    return true;
}

bool vv_amb_receive_pcm(uint64_t job, uint64_t p, uint64_t row, uint64_t start,
                        uint64_t width, uint64_t depth, uint64_t fill)
{
    AvcMacroblock *j = mb_call(job);
    uint8_t *dst = j->dest[p] + (ptrdiff_t)row * j->stride[p];
    size_t size = ((size_t)ff_h264_mb_sizes[j->h->ps.sps->chroma_format_idc] * depth + 7) / 8;
    return vive_avc_mb_pcm_row(j->sl->intra_pcm_ptr, size, dst, width << j->h->pixel_shift,
                               start, width, depth, fill, HAVE_BIGENDIAN);
}

bool vv_amb_inter(uint64_t job, uint64_t simple, uint64_t sampling)
{
    AvcMacroblock *j = mb_call(job);
    j->sampling = sampling;
    return vive_avc_mb_motion(job, j->h->cur_pic.mb_type[j->sl->mb_xy],
                              HAVE_THREADS && (j->h->avctx->active_thread_type & FF_THREAD_FRAME));
}

void ff_h264_hl_decode_mb(const H264Context *h, H264SliceContext *sl)
{
    AvcMacroblock j = {.h=h, .sl=sl};
    const SPS *s = h->ps.sps;
    vive_avc_mb_reconstruct((uintptr_t)&j, (uint8_t *)sl->ref_cache, sizeof(sl->ref_cache),
                            (const uint8_t *)sl->mb, sizeof(sl->mb), sl->non_zero_count_cache, sizeof(sl->non_zero_count_cache),
                            h->cur_pic.mb_type[sl->mb_xy], s->chroma_format_idc, h->chroma_y_shift, h->pixel_shift,
                            s->bit_depth_luma, sl->mb_x, sl->mb_y, sl->linesize, sl->uvlinesize, sl->qscale,
                            sl->chroma_qp[0], sl->chroma_qp[1], s->profile_idc, s->transform_bypass, sl->is_complex,
                            CONFIG_SMALL, CONFIG_GRAY && (h->flags & AV_CODEC_FLAG_GRAY), MB_FIELD(sl),
                            FRAME_MBAFF(h), sl->list_count, sl->deblocking_filter, sl->chroma_pred_mode, sl->cbp);
}
