/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_slice_context.h"

typedef uint64_t SWord;
static inline VVCFrameContext *vsc_frame(SWord job) { return (VVCFrameContext *)(uintptr_t)job; }
static void free_entry_array(SliceContext *sc)
{
    av_freep(&sc->eps);
    sc->nb_eps = 0;
}
bool ff_vive_vslice_grow(SWord job, SWord count, SWord *ok)
{
    VVCFrameContext *fc = vsc_frame(job);
    SliceContext **s = av_realloc_array(fc->slices,count,sizeof(*s));
    if (s) fc->slices = s;
    *ok = s != NULL;
    return true;
}
bool ff_vive_vslice_alloc(SWord job, SWord i, SWord *ok)
{
    VVCFrameContext *fc = vsc_frame(job);
    SliceContext *sc = fc->slices[i] = av_mallocz(sizeof(*sc));
    if (sc) sc->slice_idx = i;
    *ok = sc != NULL;
    return true;
}
bool ff_vive_vslice_capacity(SWord job, SWord n)
{
    vsc_frame(job)->nb_slices_allocated = n;
    return true;
}
bool ff_vive_vslice_exists(SWord job, SWord i, SWord *exists)
{
    *exists = vsc_frame(job)->slices[i] != NULL;
    return true;
}
bool ff_vive_vslice_drop_refs(SWord job, SWord i)
{
    SliceContext *sc = vsc_frame(job)->slices[i];
    av_refstruct_unref(&sc->ref);
    av_refstruct_unref(&sc->sh.r);
    return true;
}
bool ff_vive_vslice_drop_entries(SWord job, SWord i)
{
    free_entry_array(vsc_frame(job)->slices[i]);
    return true;
}
bool ff_vive_vslice_drop(SWord job, SWord i)
{
    av_free(vsc_frame(job)->slices[i]);
    return true;
}
bool ff_vive_vslice_drop_storage(SWord job)
{
    av_freep(&vsc_frame(job)->slices);
    return true;
}
bool ff_vive_vslice_clear(SWord job)
{
    vsc_frame(job)->nb_slices_allocated = vsc_frame(job)->nb_slices = 0;
    return true;
}
static int slices_realloc(VVCFrameContext *fc)
{
    SWord status;
    return vive_vvc_reserve_slices((uintptr_t)fc, fc->nb_slices_allocated, fc->nb_slices,
                                   AVERROR(ENOMEM), &status) ? (int)status : AVERROR_INVALIDDATA;
}
static void slices_free(VVCFrameContext *fc)
{
    vive_vvc_free_slices((uintptr_t)fc, fc->slices!=NULL, fc->nb_slices_allocated);
}
static void smvd_ref_idx(const VVCFrameContext *fc, SliceContext *sc)
{
    VVCSH *sh = &sc->sh;
    SWord l0,l1;
    const int poc = fc->ref ? fc->ref->poc : 0;
    if (vive_vvc_symmetric_refs((const uint8_t *)sc->rpl[0].refs,sizeof(sc->rpl[0].refs),
                                (const uint8_t *)sc->rpl[1].refs,sizeof(sc->rpl[1].refs),
                                sh->r->num_ref_idx_active[0],sh->r->num_ref_idx_active[1],poc,
                                sizeof(VVCRefPic),offsetof(VVCRefPic,poc),offsetof(VVCRefPic,is_lt),
                                HAVE_BIGENDIAN,IS_B(sh->r),sh->ref_idx_sym[0],sh->ref_idx_sym[1],&l0,&l1)) {
        sh->ref_idx_sym[0] = l0;
        sh->ref_idx_sym[1] = l1;
    }
}

typedef struct VVCEntrySet {
    SliceContext *sc;
    const uint8_t *data;
} VVCEntrySet;
static inline VVCEntrySet *vsc_entries(SWord job) { return (VVCEntrySet *)(uintptr_t)job; }
bool ff_vive_ventries_release(SWord job)
{
    free_entry_array(vsc_entries(job)->sc);
    return true;
}
bool ff_vive_ventries_alloc(SWord job, SWord n, SWord *ok)
{
    SliceContext *sc = vsc_entries(job)->sc;
    sc->eps = av_calloc(n,sizeof(*sc->eps));
    if (sc->eps) sc->nb_eps = n;
    *ok = sc->eps != NULL;
    return true;
}
bool ff_vive_ventries_cabac(SWord job, SWord i, SWord at, SWord size, SWord *status)
{
    VVCEntrySet *e = vsc_entries(job);
    *status = ff_init_cabac_decoder(&e->sc->eps[i].cc, e->data + at, size);
    return true;
}
bool ff_vive_ventries_publish(SWord job, SWord i, SWord first, SWord end)
{
    EntryPoint *ep = &vsc_entries(job)->sc->eps[i];
    ep->ctu_start = first;
    ep->ctu_end = end;
    ep->pp[LUMA].size = ep->pp[CB].size = ep->pp[CR].size = 0;
    return true;
}
static int slice_init_entry_points(SliceContext *sc, VVCFrameContext *fc, const H2645NAL *nal,
                                   const CodedBitstreamUnit *unit)
{
    const H266RawSlice *slice = unit->content_ref;
    const H266RawSliceHeader *header = sc->sh.r;
    const size_t n = header->num_entry_points;
    VVCEntrySet e = { sc, slice->data };
    SWord status;
    return vive_vvc_cabac_entries((const uint8_t *)header->sh_entry_point_offset_minus1,n*sizeof(uint32_t),
                                  (const uint8_t *)sc->sh.entry_point_start_ctu,n*sizeof(uint32_t),
                                  (const uint8_t *)nal->skipped_bytes_pos,(size_t)nal->skipped_bytes*sizeof(int),
                                  (const uint8_t *)sc->sh.ctb_addr_in_curr_slice,(size_t)sc->sh.num_ctus_in_curr_slice*sizeof(uint32_t),
                                  (uint8_t *)fc->tab.slice_idx,(size_t)fc->tab.sz.ctu_count*sizeof(int16_t),
                                  (uintptr_t)&e,n+1,sc->nb_eps,slice->data_size,slice->header_size,nal->skipped_bytes,
                                  sc->sh.num_ctus_in_curr_slice,sc->slice_idx,HAVE_BIGENDIAN,AVERROR(ENOMEM),
                                  &status) ? (int)status : AVERROR_INVALIDDATA;
}
