/* SPDX-License-Identifier: LGPL-2.1-or-later */
static SwsInternal *sws_chain_context(uint64_t handle)
{
    return (SwsInternal *)(uintptr_t)handle;
}

bool ff_vive_sws_geometry(uint64_t handle, uint64_t output, uint64_t *format, uint64_t *w,
                          uint64_t *h, uint64_t *ch, uint64_t *hsub, uint64_t *vsub)
{
    SwsInternal *c = sws_chain_context(handle);
    *format = output ? c->opts.dst_format : c->opts.src_format;
    *w = output ? c->opts.dst_w : c->opts.src_w;
    *h = output ? c->opts.dst_h : c->opts.src_h;
    *ch = output ? c->chrDstH : c->chrSrcH;
    *hsub = output ? c->chrDstHSubSample : c->chrSrcHSubSample;
    *vsub = output ? c->chrDstVSubSample : c->chrSrcVSubSample;
    return true;
}

bool ff_vive_sws_describe(uint64_t handle, uint64_t slices, uint64_t descriptors,
                          uint64_t ly, uint64_t cy)
{
    SwsInternal *c = sws_chain_context(handle);
    c->numSlice = slices;
    c->numDesc = descriptors;
    c->descIndex[0] = ly;
    c->descIndex[1] = cy;
    return true;
}

bool ff_vive_sws_half_table(uint64_t handle, uint64_t *ok)
{
    SwsInternal *c = sws_chain_context(handle);
    c->h2f_tables = av_malloc(sizeof(*c->h2f_tables));
    *ok = c->h2f_tables != NULL;
    if (*ok) {
        ff_init_half2float_tables(c->h2f_tables);
        c->input_opaque = c->h2f_tables;
    }
    return true;
}

bool ff_vive_sws_new_descriptors(uint64_t handle, uint64_t *ok)
{
    SwsInternal *c = sws_chain_context(handle);
    c->desc = av_calloc(c->numDesc, sizeof(*c->desc));
    *ok = c->desc != NULL;
    return true;
}

bool ff_vive_sws_new_slices(uint64_t handle, uint64_t *ok)
{
    SwsInternal *c = sws_chain_context(handle);
    c->slice = av_calloc(c->numSlice, sizeof(*c->slice));
    *ok = c->slice != NULL;
    return true;
}

bool ff_vive_sws_slice_at(uint64_t handle, uint64_t idx, uint64_t *address)
{
    *address = (uintptr_t)&sws_chain_context(handle)->slice[idx];
    return true;
}

bool ff_vive_sws_neutral(uint64_t address, uint64_t n, uint64_t bpc)
{
    sws_neutral_lines(slice_handle(address), n, bpc);
    return true;
}

bool ff_vive_sws_gamma_stage(uint64_t h, uint64_t i, uint64_t s, uint64_t inv, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    *status = ff_init_gamma_convert(c->desc + i, c->slice + s, inv ? c->inv_gamma : c->gamma);
    return true;
}

static uint32_t *sws_input_palette(SwsInternal *c)
{
    return usePal(c->opts.src_format) ? c->pal_yuv : (uint32_t *)c->input_rgb2yuv_table;
}

bool ff_vive_sws_luma_format(uint64_t h, uint64_t i, uint64_t s, uint64_t d, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    int ret = ff_init_desc_fmt_convert(c->desc + i, c->slice + s, c->slice + d, sws_input_palette(c));
    if (ret >= 0) c->desc[i].alpha = c->needAlpha;
    *status = ret;
    return true;
}

bool ff_vive_sws_luma_scale(uint64_t h, uint64_t i, uint64_t s, uint64_t d, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    int ret = ff_init_desc_hscale(c->desc + i, c->slice + s, c->slice + d, c->hLumFilter,
                                  c->hLumFilterPos, c->hLumFilterSize, c->lumXInc);
    if (ret >= 0) c->desc[i].alpha = c->needAlpha;
    *status = ret;
    return true;
}

bool ff_vive_sws_chroma_format(uint64_t h, uint64_t i, uint64_t s, uint64_t d, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    *status = ff_init_desc_cfmt_convert(c->desc + i, c->slice + s, c->slice + d, sws_input_palette(c));
    return true;
}

bool ff_vive_sws_chroma_scale(uint64_t h, uint64_t i, uint64_t s, uint64_t d, uint64_t enabled, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    *status = enabled
        ? ff_init_desc_chscale(c->desc + i, c->slice + s, c->slice + d, c->hChrFilter,
                               c->hChrFilterPos, c->hChrFilterSize, c->chrXInc)
        : ff_init_desc_no_chr(c->desc + i, c->slice + s, c->slice + d);
    return true;
}

bool ff_vive_sws_vertical_scale(uint64_t h, uint64_t i, uint64_t s, uint64_t d, uint64_t *status)
{
    SwsInternal *c = sws_chain_context(h);
    *status = ff_init_vscale(c, c->desc + i, c->slice + s, c->slice + d);
    return true;
}

bool ff_vive_sws_collections(uint64_t h, uint64_t *hd, uint64_t *n, uint64_t *hs, uint64_t *m)
{
    SwsInternal *c = sws_chain_context(h);
    *hd = c->desc != NULL;
    *hs = c->slice != NULL;
    *n = *hd ? c->numDesc : 0;
    *m = *hs ? c->numSlice : 0;
    return true;
}

bool ff_vive_sws_release_instance(uint64_t h, uint64_t i)
{
    av_freep(&sws_chain_context(h)->desc[i].instance);
    return true;
}

bool ff_vive_sws_release_descriptors(uint64_t h)
{
    av_freep(&sws_chain_context(h)->desc);
    return true;
}

bool ff_vive_sws_release_slices(uint64_t h)
{
    av_freep(&sws_chain_context(h)->slice);
    return true;
}

bool ff_vive_sws_release_half_table(uint64_t h)
{
    av_freep(&sws_chain_context(h)->h2f_tables);
    return true;
}

static int sws_install_chain(SwsInternal *c)
{
    uint64_t result;
    int luma, chroma;
    sws_window_capacity(c, &luma, &chroma);
    av_assert0(vive_sws_build_chain((uintptr_t)c, luma, chroma, c->vLumFilterSize, c->vChrFilterSize,
                                   MAX_LINES_AHEAD, c->dstBpc,
                                   !!(c->lumToYV12 || c->readLumPlanar || c->alpToYV12 || c->readAlpPlanar),
                                   !!(c->chrToYV12 || c->readChrPlanar), !!c->is_internal_gamma,
                                   isPlanarYUV(c->opts.dst_format) && !isGray(c->opts.dst_format) ? 2 : 1,
                                   !!isFloat16(c->opts.src_format), !!c->needs_hcscale, AVERROR(ENOMEM), &result));
    return (int)(int64_t)result;
}
