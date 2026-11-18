/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_x264.h"

typedef struct VXInput {
    AVCodecContext *ctx;
    const AVFrame *frame;
    X264Context *x;
    X264Opaque *opaque;
    void *cc;
    size_t cc_size;
    unsigned capacity;
    const AVFrameSideData *regions;
    const AVVideoHint *hint;
} VXInput;

static VXInput *input(uint64_t job) { return (VXInput *)(uintptr_t)job; }
static x264_picture_t *pic(uint64_t job) { return &input(job)->x->pic; }
static x264_sei_t *sei(uint64_t job) { return &pic(job)->extra_sei; }
static x264_sei_payload_t *slot(uint64_t job) { return &sei(job)->payloads[sei(job)->num_payloads]; }

bool ff_vxi_begin(uint64_t job, uint64_t *csp, uint64_t *depth, uint64_t *planes, uint64_t *high)
{
    VXInput *i = input(job);
    x264_picture_init(pic(job));
    *csp = i->x->params.i_csp;
    *depth = i->x->params.i_bitdepth;
    *planes = av_pix_fmt_count_planes(i->ctx->pix_fmt);
    *high = X264_CSP_HIGH_DEPTH;
    return true;
}

bool ff_vxi_layout(uint64_t job, uint64_t csp, uint64_t planes)
{
    pic(job)->img.i_csp = csp;
    pic(job)->img.i_plane = planes;
    pic(job)->i_pts = input(job)->frame->pts;
    return true;
}

bool ff_vxi_plane(uint64_t job, uint64_t k)
{
    pic(job)->img.plane[k] = input(job)->frame->data[k];
    pic(job)->img.i_stride[k] = input(job)->frame->linesize[k];
    return true;
}

bool ff_vxi_clear_previous(uint64_t job)
{
    opaque_uninit(input(job)->opaque);
    return true;
}

bool ff_vxi_copy_opaque(uint64_t job, uint64_t *rc)
{
    VXInput *i = input(job);
    i->opaque->frame_opaque = i->frame->opaque;
    *rc = av_buffer_replace(&i->opaque->frame_opaque_ref, i->frame->opaque_ref);
    return true;
}

bool ff_vxi_clock(uint64_t *value) { *value = av_gettime(); return true; }

bool ff_vxi_stamp(uint64_t job, uint64_t clock, uint64_t *index, uint64_t *count)
{
    VXInput *i = input(job);
    i->opaque->duration = i->frame->duration;
    i->opaque->wallclock = clock;
    pic(job)->opaque = i->opaque;
    *index = i->x->next_reordered_opaque;
    *count = i->x->nb_reordered_opaque;
    return true;
}
bool ff_vxi_next(uint64_t job, uint64_t n) { input(job)->x->next_reordered_opaque = n; return true; }

bool ff_vxi_type(uint64_t job, uint64_t *kind, uint64_t *force)
{
    *kind = input(job)->frame->pict_type;
    *force = input(job)->x->forced_idr > 0;
    return true;
}
bool ff_vxi_set_type(uint64_t job, uint64_t type) { pic(job)->i_type = type; return true; }

bool ff_vxi_features(uint64_t job, uint64_t *cc, uint64_t *udu)
{
    *cc = input(job)->x->a53_cc;
    *udu = input(job)->x->udu_sei;
    return true;
}

bool ff_vxi_caption(uint64_t job, uint64_t *rc, uint64_t *present)
{
    VXInput *i = input(job);
    *rc = ff_alloc_a53_sei(i->frame, 0, &i->cc, &i->cc_size);
    *present = !!i->cc;
    return true;
}

bool ff_vxi_caption_slot(uint64_t job, uint64_t *ok)
{
    sei(job)->payloads = av_mallocz(sizeof(x264_sei_payload_t));
    *ok = !!sei(job)->payloads;
    return true;
}

bool ff_vxi_drop_caption(uint64_t job) { av_free(input(job)->cc); return true; }

bool ff_vxi_attach_caption(uint64_t job)
{
    slot(job)->payload = input(job)->cc;
    slot(job)->payload_size = input(job)->cc_size;
    slot(job)->payload_type = SEI_TYPE_USER_DATA_REGISTERED_ITU_T_T35;
    sei(job)->sei_free = av_free;
    sei(job)->num_payloads++;
    return true;
}

bool ff_vxi_side_count(uint64_t job, uint64_t *n) { *n = input(job)->frame->nb_side_data; return true; }
bool ff_vxi_user_data(uint64_t job, uint64_t n, uint64_t *user)
{
    *user = input(job)->frame->side_data[n]->type == AV_FRAME_DATA_SEI_UNREGISTERED;
    return true;
}
bool ff_vxi_payload_slot(uint64_t job, uint64_t *ok)
{
    x264_sei_t *s = sei(job);
    void *next = av_fast_realloc(s->payloads, &input(job)->capacity, (s->num_payloads + 1) * sizeof(*s->payloads));
    *ok = !!next;
    if (next) s->payloads = next;
    return true;
}
bool ff_vxi_payload_copy(uint64_t job, uint64_t n, uint64_t *ok)
{
    AVFrameSideData *data = input(job)->frame->side_data[n];
    slot(job)->payload = av_memdup(data->data, data->size);
    *ok = !!slot(job)->payload;
    return true;
}
bool ff_vxi_attach_payload(uint64_t job, uint64_t n)
{
    slot(job)->payload_type = SEI_TYPE_USER_DATA_UNREGISTERED;
    slot(job)->payload_size = input(job)->frame->side_data[n]->size;
    sei(job)->sei_free = av_free;
    sei(job)->num_payloads++;
    return true;
}

bool ff_vxi_payload_count(uint64_t job, uint64_t *n) { *n = sei(job)->num_payloads; return true; }
bool ff_vxi_release_payload(uint64_t job, uint64_t n) { av_free(sei(job)->payloads[n].payload); return true; }
bool ff_vxi_release_picture(uint64_t job)
{
    av_freep(&sei(job)->payloads);
    av_freep(&pic(job)->prop.quant_offsets);
    av_freep(&pic(job)->prop.mb_info);
    sei(job)->num_payloads = 0;
    return true;
}

bool ff_vxi_regions(uint64_t job, uint64_t *present)
{
    VXInput *i = input(job);
    i->regions = av_frame_get_side_data(i->frame, AV_FRAME_DATA_REGIONS_OF_INTEREST);
    *present = !!i->regions;
    return true;
}
bool ff_vxi_roi_mode(uint64_t job, uint64_t *aq, uint64_t *interlaced, uint64_t *warned)
{
    VXInput *i = input(job);
    *aq = i->x->params.rc.i_aq_mode != X264_AQ_NONE;
    *interlaced = i->frame->flags & AV_FRAME_FLAG_INTERLACED;
    *warned = i->x->roi_warned;
    return true;
}
bool ff_vxi_roi_warning(uint64_t job, uint64_t kind)
{
    input(job)->x->roi_warned = 1;
    av_log(input(job)->ctx, AV_LOG_WARNING, "%s\n", kind ?
           "interlaced_frame not supported for ROI encoding yet, skipping ROI." :
           "Adaptive quantization must be enabled to use ROI encoding, skipping ROI.");
    return true;
}
bool ff_vxi_roi_storage(uint64_t job, uint64_t *size, uint64_t *stride)
{
    const AVFrameSideData *sd = input(job)->regions;
    *size = sd->size;
    *stride = *size >= sizeof(AVRegionOfInterest) ? AV_RN32(sd->data) : 0;
    if (*stride < sizeof(AVRegionOfInterest)) *stride = 0;
    return true;
}
bool ff_vxi_allocate_offsets(uint64_t job, uint64_t n, uint64_t *ok)
{
    pic(job)->prop.quant_offsets = av_calloc(n, sizeof(float));
    *ok = !!pic(job)->prop.quant_offsets;
    return true;
}
bool ff_vxi_region(uint64_t job, uint64_t at, uint64_t *left, uint64_t *top, uint64_t *right, uint64_t *bottom,
                   uint64_t *num, uint64_t *den)
{
    AVRegionOfInterest r;
    memcpy(&r, input(job)->regions->data + at, sizeof(r));
    *left = r.left; *top = r.top; *right = r.right; *bottom = r.bottom;
    *num = r.qoffset.num; *den = r.qoffset.den;
    return true;
}
bool ff_vxi_draw_region(uint64_t job, uint64_t cols, uint64_t rows, uint64_t left, uint64_t top, uint64_t right,
                        uint64_t bottom, uint64_t num, uint64_t den, uint64_t range)
{
    return vive_x264_roi_rectangle((uint8_t *)pic(job)->prop.quant_offsets, cols * rows * sizeof(float),
                                   cols, rows, left, top, right, bottom, num, den, range, HAVE_BIGENDIAN);
}
bool ff_vxi_attach_offsets(uint64_t job) { pic(job)->prop.quant_offsets_free = av_free; return true; }
bool ff_vxi_roi_error(uint64_t job, uint64_t kind)
{
    av_log(input(job)->ctx, AV_LOG_ERROR, "%s\n", kind ?
           "AVRegionOfInterest.qoffset.den must not be zero." : "Invalid AVRegionOfInterest.self_size.");
    return true;
}
bool ff_vxi_video_hint(uint64_t job, uint64_t *present)
{
    const AVFrameSideData *sd = av_frame_get_side_data(input(job)->frame, AV_FRAME_DATA_VIDEO_HINT);
    input(job)->hint = sd ? (const AVVideoHint *)sd->data : NULL;
    *present = !!sd;
    return true;
}
bool ff_vxi_hints(uint64_t job, uint64_t *changed, uint64_t *count, uint64_t *constant)
{
    const AVVideoHint *hint = input(job)->hint;
    *changed = hint->type == AV_VIDEO_HINT_TYPE_CHANGED;
    *count = hint->nb_rects;
    *constant = X264_MBINFO_CONSTANT;
    return true;
}
bool ff_vxi_hint_rect(uint64_t job, uint64_t n, uint64_t *x, uint64_t *y, uint64_t *width, uint64_t *height)
{
    const AVVideoRect *rect = (const AVVideoRect *)av_video_hint_rects(input(job)->hint) + n;
    *x = rect->x; *y = rect->y; *width = rect->width; *height = rect->height;
    return true;
}
bool ff_vxi_allocate_hint(uint64_t job, uint64_t n, uint64_t *ok)
{
    pic(job)->prop.mb_info = av_calloc(n, 1);
    *ok = !!pic(job)->prop.mb_info;
    return true;
}
bool ff_vxi_draw_hints(uint64_t job, uint64_t cols, uint64_t rows, uint64_t changed, uint64_t count,
                       uint64_t constant, uint64_t *ok)
{
    *ok = vive_x264_mb_map(job, pic(job)->prop.mb_info, cols*rows, cols, rows, changed, count, constant);
    return true;
}
bool ff_vxi_discard_hint(uint64_t job) { av_freep(&pic(job)->prop.mb_info); return true; }
bool ff_vxi_attach_hint(uint64_t job) { pic(job)->prop.mb_info_free = av_free; return true; }
bool ff_vxi_hint_warning(uint64_t job, uint64_t err)
{
    av_log(input(job)->ctx, AV_LOG_WARNING, "setup_mb_info failed with error: %s\n", av_err2str((int)err));
    return true;
}
bool ff_vxi_dimensions(uint64_t job, uint64_t *w, uint64_t *h)
{
    *w = input(job)->frame->width;
    *h = input(job)->frame->height;
    return true;
}

#include "reconfigure.h"

static int setup_frame(AVCodecContext *ctx, const AVFrame *f, x264_picture_t **result)
{
    X264Context *x = ctx->priv_data;
    VXInput i = { ctx, f, x, &x->reordered_opaque[x->next_reordered_opaque] };
    uint64_t rc;
    av_assert0(vive_x264_input((uintptr_t)&i, f != NULL, !!(ctx->flags & AV_CODEC_FLAG_COPY_OPAQUE),
                               !!(ctx->export_side_data & AV_CODEC_EXPORT_DATA_PRFT), AVERROR(ENOMEM), AVERROR(EINVAL), &rc));
    *result = !rc && f ? &x->pic : NULL;
    return rc;
}
