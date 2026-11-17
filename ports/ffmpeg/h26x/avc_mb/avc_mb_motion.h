/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Map checked partition and interpolation decisions onto FFmpeg's selected DSP tables.
 */
bool vv_amc_view(uint64_t job, uint64_t *bx, uint64_t *by, uint64_t *field,
                 uint64_t *wmb, uint64_t *hmb, uint64_t *high, uint64_t *sampling, uint64_t *gray,
                 uint64_t *line, uint64_t *uvline, uint64_t *raw_uv)
{
    AvcMacroblock *j = mb_call(job);
    *bx = j->sl->mb_x; *by = j->sl->mb_y;
    *field = MB_FIELD(j->sl);
    *wmb = j->h->mb_width; *hmb = j->h->mb_height;
    *high = j->h->pixel_shift; *sampling = j->sampling;
    *gray = CONFIG_GRAY && (j->h->flags & AV_CODEC_FLAG_GRAY);
    *line = j->sl->mb_linesize; *uvline = j->sl->mb_uvlinesize; *raw_uv = j->sl->uvlinesize;
    return true;
}

bool vv_amc_vector(uint64_t job, uint64_t list, uint64_t cache, uint64_t *ref, uint64_t *x, uint64_t *y)
{
    H264SliceContext *s = mb_call(job)->sl;
    *ref = s->ref_cache[list][cache];
    *x = s->mv_cache[list][cache][0];
    *y = s->mv_cache[list][cache][1];
    return true;
}
bool vv_amc_field(uint64_t job, uint64_t list, uint64_t ref, uint64_t *value)
{
    *value = mb_call(job)->sl->ref_list[list][ref].reference;
    return true;
}
bool vv_amc_weights(uint64_t job, uint64_t *mode, uint64_t *chroma)
{
    H264PredWeightTable *p = &mb_call(job)->sl->pwt;
    *mode = p->use_weight; *chroma = p->use_weight_chroma;
    return true;
}
bool vv_amc_implicit(uint64_t job, uint64_t r0, uint64_t r1, uint64_t parity, uint64_t *weight)
{
    *weight = mb_call(job)->sl->pwt.implicit_weight[r0][r1][parity];
    return true;
}
bool vv_amc_weights_at(uint64_t job, uint64_t plane, uint64_t list, uint64_t ref,
                       uint64_t *denom, uint64_t *weight, uint64_t *offset)
{
    H264PredWeightTable *p = &mb_call(job)->sl->pwt;
    if (plane) {
        *denom = p->chroma_log2_weight_denom;
        *weight = p->chroma_weight[ref][list][plane-1][0];
        *offset = p->chroma_weight[ref][list][plane-1][1];
    } else {
        *denom = p->luma_log2_weight_denom;
        *weight = p->luma_weight[ref][list][0];
        *offset = p->luma_weight[ref][list][1];
    }
    return true;
}
bool vv_amc_prepare(uint64_t job, uint64_t yoff, uint64_t coff, uint64_t scratch, uint64_t cr, uint64_t y)
{
    AvcMacroblock *j = mb_call(job);
    j->output[0] = j->dest[0] + (int64_t)yoff;
    j->output[1] = j->dest[1] ? j->dest[1] + (int64_t)coff : NULL;
    j->output[2] = j->dest[2] ? j->dest[2] + (int64_t)coff : NULL;
    if (scratch) {
        j->scratch[0] = j->sl->bipred_scratchpad + (int64_t)y;
        j->scratch[1] = j->sl->bipred_scratchpad;
        j->scratch[2] = j->sl->bipred_scratchpad + (int64_t)cr;
    }
    return true;
}
bool vv_amc_extend(uint64_t job, uint64_t list, uint64_t ref, uint64_t plane, uint64_t offset, uint64_t line,
                   uint64_t width, uint64_t height, uint64_t x, uint64_t y, uint64_t pw, uint64_t ph)
{
    AvcMacroblock *j = mb_call(job);
    const uint8_t *src = j->sl->ref_list[list][ref].data[plane] + (int64_t)offset;
    j->h->vdsp.emulated_edge_mc(j->sl->edge_emu_buffer, src, (int64_t)line, (int64_t)line,
                                (int)width, (int)height, (int)x, (int)y, (int)pw, (int)ph);
    return true;
}
bool vv_amc_qpel(uint64_t job, uint64_t list, uint64_t ref, uint64_t plane, uint64_t emu, uint64_t source,
                 uint64_t scratch, uint64_t dest, uint64_t bank, uint64_t phase, uint64_t average)
{
    AvcMacroblock *j = mb_call(job);
    const uint8_t *src = emu ? j->sl->edge_emu_buffer : j->sl->ref_list[list][ref].data[plane];
    uint8_t *dst = scratch ? j->scratch[plane] : j->output[plane];
    const H264QpelContext *q = &j->h->h264qpel;
    qpel_mc_func op = (average ? q->avg_h264_qpel_pixels_tab : q->put_h264_qpel_pixels_tab)[bank][phase];
    op(dst + (int64_t)dest, src + (int64_t)source, j->sl->mb_linesize);
    return true;
}
bool vv_amc_chroma(uint64_t job, uint64_t list, uint64_t ref, uint64_t plane, uint64_t emu, uint64_t source,
                   uint64_t scratch, uint64_t bank, uint64_t height, uint64_t x, uint64_t y, uint64_t average)
{
    AvcMacroblock *j = mb_call(job);
    const uint8_t *src = emu ? j->sl->edge_emu_buffer : j->sl->ref_list[list][ref].data[plane];
    uint8_t *dst = scratch ? j->scratch[plane] : j->output[plane];
    const H264ChromaContext *c = &j->h->h264chroma;
    h264_chroma_mc_func op = (average ? c->avg_h264_chroma_pixels_tab : c->put_h264_chroma_pixels_tab)[bank];
    op(dst, src + (int64_t)source, j->sl->mb_uvlinesize, height, x, y);
    return true;
}
bool vv_amc_weight(uint64_t job, uint64_t plane, uint64_t bank, uint64_t height, uint64_t denom,
                   uint64_t weight, uint64_t offset)
{
    AvcMacroblock *j = mb_call(job);
    j->h->h264dsp.weight_pixels_tab[bank](j->output[plane], j->stride[plane], height, denom, (int)weight, (int)offset);
    return true;
}
bool vv_amc_biweight(uint64_t job, uint64_t plane, uint64_t bank, uint64_t height, uint64_t denom,
                     uint64_t w0, uint64_t w1, uint64_t offset)
{
    AvcMacroblock *j = mb_call(job);
    j->h->h264dsp.biweight_pixels_tab[bank](j->output[plane], j->scratch[plane], j->stride[plane],
                                            height, denom, (int)w0, (int)w1, (int)offset);
    return true;
}
bool vv_amc_prefetch(uint64_t job, uint64_t list, uint64_t ref, uint64_t plane, uint64_t offset,
                     uint64_t uv, uint64_t count)
{
    AvcMacroblock *j = mb_call(job);
    uint8_t **src = j->sl->ref_list[list][ref].data;
    ptrdiff_t step = uv ? src[2] - src[1] : j->sl->linesize;
    j->h->vdsp.prefetch(src[plane] + (int64_t)offset, step, count);
    return true;
}
bool vv_amc_sub(uint64_t job, uint64_t i, uint64_t *kind)
{
    *kind = mb_call(job)->sl->sub_mb_type[i];
    return true;
}
bool vv_amc_wait(uint64_t job)
{
#if HAVE_THREADS
    AvcMacroblock *j = mb_call(job);
    await_references(j->h, j->sl);
#endif
    return true;
}
