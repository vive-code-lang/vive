/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HEVC decoder AVFrame, RefStruct, allocator and metadata ABI.
 */
#include <stdbool.h>
#include <stdint.h>

bool vive_hevc_ref_new(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hevc_ref_missing(uint64_t, uint64_t, uint64_t, uint64_t *);

static inline HEVCContext *ha_context(uint64_t ctx) { return (HEVCContext *)(uintptr_t)ctx; }
static inline HEVCFrame *ha_frame(uint64_t ref) { return (HEVCFrame *)(uintptr_t)ref; }
static inline HEVCLayerContext *ha_layer(uint64_t layer) { return (HEVCLayerContext *)(uintptr_t)layer; }

int ff_hevc_set_new_ref(HEVCContext *s, HEVCLayerContext *l, int poc)
{
    uint64_t error;
    if (!vive_hevc_ref_new((uintptr_t)s, (uintptr_t)l, (uint32_t)poc, &error) || error == 1)
        return AVERROR_INVALIDDATA;
    return error == 2 ? AVERROR(ENOMEM) : 0;
}

static HEVCFrame *generate_missing_ref(HEVCContext *s, HEVCLayerContext *l, int poc)
{
    uint64_t ref;
    return vive_hevc_ref_missing((uintptr_t)s, (uintptr_t)l, (uint32_t)poc, &ref)
           ? ha_frame(ref) : NULL;
}

bool ff_vive_halloc_capacity(uint64_t layer, uint64_t *count)
{
    *count = FF_ARRAY_ELEMS(ha_layer(layer)->DPB);
    return true;
}

bool ff_vive_halloc_at(uint64_t layer, uint64_t index, uint64_t *ref)
{
    *ref = (uintptr_t)&ha_layer(layer)->DPB[index];
    return true;
}

bool ff_vive_halloc_progress(uint64_t ctx, uint64_t ref)
{
    return ff_progress_frame_alloc(ha_context(ctx)->avctx, &ha_frame(ref)->tf) >= 0;
}

bool ff_vive_halloc_has_lcevc(uint64_t ctx, uint64_t *present)
{
    *present = ha_context(ctx)->sei.common.lcevc.info != NULL;
    return true;
}

bool ff_vive_halloc_lcevc(uint64_t ctx, uint64_t ref)
{
    HEVCContext *s = ha_context(ctx);
    return ff_frame_new_side_data_from_buf(s->avctx, ha_frame(ref)->f, AV_FRAME_DATA_LCEVC,
                                           &s->sei.common.lcevc.info) >= 0;
}

bool ff_vive_halloc_alpha_mode(uint64_t ctx, uint64_t *alpha)
{
    *alpha = ff_hevc_is_alpha_video(ha_context(ctx));
    return true;
}

bool ff_vive_halloc_view_spec(uint64_t ctx, uint64_t layer, uint64_t *layers, uint64_t *view)
{
    const HEVCVPS *vps = ha_layer(layer)->sps->vps;
    *layers = vps->nb_layers;
    *view = vps->view_id[ha_context(ctx)->cur_layer];
    return true;
}

bool ff_vive_halloc_view(uint64_t ref, uint64_t view)
{
    AVFrame *f = ha_frame(ref)->f;
    AVFrameSideData *sd = av_frame_side_data_new(&f->side_data, &f->nb_side_data,
                                                  AV_FRAME_DATA_VIEW_ID, sizeof(int), 0);
    if (!sd)
        return false;
    *(int*)sd->data = view;
    return true;
}

bool ff_vive_halloc_display_views(uint64_t ctx, uint64_t *displays, uint64_t *left, uint64_t *right)
{
    const HEVCSEITDRDI *d = &ha_context(ctx)->sei.tdrdi;
    *displays = d->num_ref_displays;
    *left = d->left_view_id[0];
    *right = d->right_view_id[0];
    return true;
}

bool ff_vive_halloc_stereo(uint64_t ref, uint64_t eye)
{
    static const enum AVStereo3DView views[] = {
        AV_STEREO3D_VIEW_UNSPEC, AV_STEREO3D_VIEW_LEFT, AV_STEREO3D_VIEW_RIGHT
    };
    AVStereo3D *stereo = av_stereo3d_create_side_data(ha_frame(ref)->f);
    if (!stereo)
        return false;
    stereo->type = AV_STEREO3D_FRAMESEQUENCE;
    stereo->view = views[eye];
    return true;
}

bool ff_vive_halloc_picture_buffer(uint64_t ctx, uint64_t ref)
{
    return ff_thread_get_buffer(ha_context(ctx)->avctx, ha_frame(ref)->f, AV_GET_BUFFER_FLAG_REF) >= 0;
}

bool ff_vive_halloc_list_layout(uint64_t ctx, uint64_t *count, uint64_t *element, uint64_t *limit)
{
    *count = (size_t)ha_context(ctx)->pkt.nb_nals;
    *element = sizeof(RefPicListTab);
    *limit = SIZE_MAX;
    return true;
}

bool ff_vive_halloc_list_storage(uint64_t ref, uint64_t bytes, uint64_t count)
{
    HEVCFrame *f = ha_frame(ref);
    f->rpl = av_refstruct_allocz(bytes);
    if (!f->rpl)
        return false;
    f->nb_rpl_elems = (int)count;
    return true;
}

bool ff_vive_halloc_motion(uint64_t layer, uint64_t ref)
{
    HEVCFrame *f = ha_frame(ref);
    f->tab_mvf = av_refstruct_pool_get(ha_layer(layer)->tab_mvf_pool);
    return f->tab_mvf != NULL;
}

bool ff_vive_halloc_list_pool(uint64_t layer, uint64_t ref)
{
    HEVCFrame *f = ha_frame(ref);
    f->rpl_tab = av_refstruct_pool_get(ha_layer(layer)->rpl_tab_pool);
    return f->rpl_tab != NULL;
}

bool ff_vive_halloc_ctb_shape(uint64_t layer, uint64_t *width, uint64_t *height)
{
    const HEVCSPS *sps = ha_layer(layer)->sps;
    *width = sps->ctb_width;
    *height = sps->ctb_height;
    return true;
}

bool ff_vive_halloc_ctb_count(uint64_t ref, uint64_t count)
{
    ha_frame(ref)->ctb_count = count;
    return true;
}

bool ff_vive_halloc_ctb_first(uint64_t ref, uint64_t at)
{
    HEVCFrame *f = ha_frame(ref);
    f->rpl_tab[at] = f->rpl;
    return true;
}

bool ff_vive_halloc_structure(uint64_t ctx, uint64_t *structure)
{
    *structure = ha_context(ctx)->sei.picture_timing.picture_struct;
    return true;
}

bool ff_vive_halloc_fields(uint64_t ref, uint64_t first, uint64_t interlaced)
{
    ha_frame(ref)->f->flags |= (first * AV_FRAME_FLAG_TOP_FIELD_FIRST) | (interlaced * AV_FRAME_FLAG_INTERLACED);
    return true;
}

bool ff_vive_halloc_hardware(uint64_t ctx, uint64_t ref)
{
    return ff_hwaccel_frame_priv_alloc(ha_context(ctx)->avctx, &ha_frame(ref)->hwaccel_picture_private) >= 0;
}

bool ff_vive_halloc_pps(uint64_t ctx, uint64_t ref)
{
    ha_frame(ref)->pps = av_refstruct_ref_c(ha_context(ctx)->pps);
    return true;
}

bool ff_vive_halloc_base(uint64_t ctx, uint64_t *base)
{
    *base = (uintptr_t)&ha_context(ctx)->layers[0];
    return true;
}

bool ff_vive_halloc_alpha_frames(uint64_t ctx, uint64_t ref, uint64_t *alpha, uint64_t *base)
{
    *alpha = (uintptr_t)ha_frame(ref)->f;
    *base = (uintptr_t)ha_context(ctx)->layers[0].cur_frame->f;
    return true;
}

bool ff_vive_halloc_drop(uint64_t ref)
{
    ff_hevc_unref_frame(ha_frame(ref), ~0);
    return true;
}

bool ff_vive_halloc_full(uint64_t ctx)
{
    av_log(ha_context(ctx)->avctx, AV_LOG_ERROR, "Error allocating frame, DPB full.\n");
    return true;
}

bool ff_vive_halloc_duplicate(uint64_t ctx, uint64_t poc)
{
    av_log(ha_context(ctx)->avctx, AV_LOG_ERROR, "Duplicate POC in a sequence: %d.\n", (int32_t)poc);
    return true;
}

bool ff_vive_halloc_publish(uint64_t ctx, uint64_t layer, uint64_t ref)
{
    ha_context(ctx)->cur_frame = ha_layer(layer)->cur_frame = ha_frame(ref);
    ha_context(ctx)->collocated_ref = NULL;
    return true;
}

bool ff_vive_halloc_parent_index(uint64_t ctx, uint64_t *index)
{
    const HEVCLayerContext *l = &ha_context(ctx)->layers[0];
    *index = l->cur_frame ? (uint32_t)(l->cur_frame - l->DPB) : UINT32_MAX;
    return true;
}

bool ff_vive_halloc_output(uint64_t ctx, uint64_t *type, uint64_t *poc, uint64_t *recovery,
                           uint64_t *requested, uint64_t *corrupt, uint64_t *all)
{
    const HEVCContext *s = ha_context(ctx);
    *type = s->nal_unit_type;
    *poc = (uint32_t)s->poc;
    *recovery = (uint32_t)s->recovery_poc;
    *requested = s->sh.pic_output_flag;
    *corrupt = !!(s->avctx->flags & AV_CODEC_FLAG_OUTPUT_CORRUPT);
    *all = !!(s->avctx->flags2 & AV_CODEC_FLAG2_SHOW_ALL);
    return true;
}

bool ff_vive_halloc_set_picture(uint64_t layer, uint64_t ref, uint64_t parent, uint64_t poc, uint64_t flags)
{
    HEVCFrame *f = ha_frame(ref);
    const HEVCWindow *w = &ha_layer(layer)->sps->output_window;
    f->base_layer_frame = (int32_t)parent;
    f->flags = flags;
    f->poc = (int32_t)poc;
    f->f->crop_left = w->left_offset;
    f->f->crop_right = w->right_offset;
    f->f->crop_top = w->top_offset;
    f->f->crop_bottom = w->bottom_offset;
    return true;
}

bool ff_vive_halloc_missing_spec(uint64_t ctx, uint64_t layer, uint64_t *sps,
                                 uint64_t *hardware, uint64_t *threaded)
{
    const AVCodecContext *v = ha_context(ctx)->avctx;
    *sps = (uintptr_t)ha_layer(layer)->sps;
    *hardware = v->hwaccel != NULL;
    *threaded = v->active_thread_type == FF_THREAD_FRAME;
    return true;
}

bool ff_vive_halloc_set_missing(uint64_t ref, uint64_t poc)
{
    ha_frame(ref)->poc = (int32_t)poc;
    ha_frame(ref)->flags = HEVC_FRAME_FLAG_UNAVAILABLE;
    return true;
}

bool ff_vive_halloc_report(uint64_t ref)
{
    ff_progress_frame_report(&ha_frame(ref)->tf, INT_MAX);
    return true;
}
