/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_arrays.h>

static inline HEVCLayerContext *harray_layer(uint64_t layer)
{
    return (HEVCLayerContext *)(uintptr_t)layer;
}

static inline const HEVCSPS *harray_sps(uint64_t sps)
{
    return (const HEVCSPS *)(uintptr_t)sps;
}

bool ff_vive_harray_dimensions(uint64_t handle, uint64_t *w, uint64_t *h, uint64_t *shift,
                               uint64_t *cols, uint64_t *rows)
{
    const HEVCSPS *sps = harray_sps(handle);
    *w = sps->width;
    *h = sps->height;
    *shift = sps->log2_min_cb_size;
    *cols = sps->ctb_width;
    *rows = sps->ctb_height;
    return true;
}

bool ff_vive_harray_blocks(uint64_t handle, uint64_t *cbw, uint64_t *cbh, uint64_t *tbw,
                           uint64_t *tbh, uint64_t *puw, uint64_t *puh)
{
    const HEVCSPS *sps = harray_sps(handle);
    *cbw = sps->min_cb_width;
    *cbh = sps->min_cb_height;
    *tbw = sps->min_tb_width;
    *tbh = sps->min_tb_height;
    *puw = sps->min_pu_width;
    *puh = sps->min_pu_height;
    return true;
}

bool ff_vive_harray_sao(uint64_t handle, uint64_t *enabled, uint64_t *chroma, uint64_t *wide)
{
    const HEVCSPS *sps = harray_sps(handle);
    *enabled = sps->sao_enabled;
    *chroma = sps->chroma_format_idc;
    *wide = sps->pixel_shift;
    return true;
}

bool ff_vive_harray_subsampling(uint64_t handle, uint64_t plane, uint64_t *h, uint64_t *v)
{
    const HEVCSPS *sps = harray_sps(handle);
    *h = sps->hshift[plane];
    *v = sps->vshift[plane];
    return true;
}

bool ff_vive_harray_boundaries(uint64_t layer, uint64_t w, uint64_t h)
{
    harray_layer(layer)->bs_width = w;
    harray_layer(layer)->bs_height = h;
    return true;
}

/* Identical field IDs are used when acquiring and releasing native buffers.
 * The two RefStruct pool fields own typed elements through a different API. */
#define HEVC_PICTURE_ARRAYS(X)                         \
    X(0, sao) X(1, deblock) X(2, skip_flag)            \
    X(3, tab_ct_depth) X(4, cbf_luma) X(5, tab_ipm)    \
    X(6, is_pcm) X(7, filter_slice_edges)             \
    X(8, tab_slice_address) X(9, qp_y_tab)            \
    X(10, horizontal_bs) X(11, vertical_bs)           \
    X(14, sao_pixel_buffer_h[0]) X(15, sao_pixel_buffer_v[0]) \
    X(16, sao_pixel_buffer_h[1]) X(17, sao_pixel_buffer_v[1]) \
    X(18, sao_pixel_buffer_h[2]) X(19, sao_pixel_buffer_v[2])

bool ff_vive_harray_acquire(uint64_t layer, uint64_t field, uint64_t elements,
                            uint64_t zero, uint64_t *ok)
{
    HEVCLayerContext *l = harray_layer(layer);
    switch (field) {
#define ACQUIRE(id, member)                                                  \
    case id:                                                                 \
        l->member = zero ? av_calloc(elements, sizeof(*l->member))            \
                         : av_malloc_array(elements, sizeof(*l->member));     \
        *ok = l->member != NULL;                                             \
        break;
        HEVC_PICTURE_ARRAYS(ACQUIRE)
#undef ACQUIRE
    case 12:
        l->tab_mvf_pool = av_refstruct_pool_alloc(elements * sizeof(MvField), 0);
        *ok = l->tab_mvf_pool != NULL;
        break;
    case 13:
        l->rpl_tab_pool = av_refstruct_pool_alloc(elements * sizeof(RefPicListTab), 0);
        *ok = l->rpl_tab_pool != NULL;
        break;
    }
    return true;
}

bool ff_vive_harray_release(uint64_t layer, uint64_t field)
{
    HEVCLayerContext *l = harray_layer(layer);
    switch (field) {
#define RELEASE(id, member) case id: av_freep(&l->member); break;
        HEVC_PICTURE_ARRAYS(RELEASE)
#undef RELEASE
    case 12: av_refstruct_pool_uninit(&l->tab_mvf_pool); break;
    case 13: av_refstruct_pool_uninit(&l->rpl_tab_pool); break;
    }
    return true;
}
#undef HEVC_PICTURE_ARRAYS

bool ff_vive_harray_forget_layer(uint64_t layer)
{
    av_refstruct_unref(&harray_layer(layer)->sps);
    return true;
}

bool ff_vive_harray_forget_vps(uint64_t ctx)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)ctx;
    av_refstruct_unref(&s->vps);
    return true;
}

bool ff_vive_harray_activate(uint64_t ctx, uint64_t handle)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)ctx;
    const HEVCSPS *sps = harray_sps(handle);
    ff_hevc_pred_init(&s->hpc, sps->bit_depth);
    ff_hevc_dsp_init(&s->hevcdsp, sps->bit_depth);
    ff_videodsp_init(&s->vdsp, sps->bit_depth);
    return true;
}

bool ff_vive_harray_retain(uint64_t ctx, uint64_t layer, uint64_t handle)
{
    HEVCContext *s = (HEVCContext *)(uintptr_t)ctx;
    const HEVCSPS *sps = harray_sps(handle);
    harray_layer(layer)->sps = av_refstruct_ref_c(sps);
    s->vps = av_refstruct_ref_c(sps->vps);
    return true;
}

static void pic_arrays_free(HEVCLayerContext *l)
{
    vive_hevc_release_arrays((uintptr_t)l);
}

static int hevc_surface_set_sps(HEVCContext *s, HEVCLayerContext *l, const HEVCSPS *sps)
{
    return vive_hevc_activate_sps((uintptr_t)s, (uintptr_t)l, (uintptr_t)sps) ? 0 : AVERROR(ENOMEM);
}
