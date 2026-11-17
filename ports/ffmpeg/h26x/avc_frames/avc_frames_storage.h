/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct AvcFrameStore {
    H264Context *h;
    H264SliceContext *sl;
    H264Picture *picture;
} AvcFrameStore;

static AvcFrameStore *avc_store(uint64_t job) { return (AvcFrameStore *)(uintptr_t)job; }

typedef struct AvcScratchSlot {
    void *pointer;
    unsigned *capacity;
} AvcScratchSlot;

static AvcScratchSlot avc_scratch_slot(H264SliceContext *sl, unsigned kind)
{
    const AvcScratchSlot slots[] = {
        { &sl->bipred_scratchpad, &sl->bipred_scratchpad_allocated },
        { &sl->edge_emu_buffer, &sl->edge_emu_buffer_allocated },
        { &sl->top_borders[0], &sl->top_borders_allocated[0] },
        { &sl->top_borders[1], &sl->top_borders_allocated[1] }
    };
    return slots[kind];
}
bool vvaft_scratch(uint64_t job, uint64_t kind, uint64_t bytes, uint64_t *ok)
{
    AvcScratchSlot s = avc_scratch_slot(avc_store(job)->sl, kind);
    void *value;
    if (kind < 2)
        av_fast_malloc(s.pointer, s.capacity, bytes);
    else
        av_fast_mallocz(s.pointer, s.capacity, bytes);
    memcpy(&value, s.pointer, sizeof(value));
    *ok = value != NULL;
    return true;
}
bool vvaft_free_scratch(uint64_t job, uint64_t kind)
{
    AvcScratchSlot s = avc_scratch_slot(avc_store(job)->sl, kind);
    av_freep(s.pointer);
    *s.capacity = 0;
    return true;
}
bool vvaft_dimensions(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *stride)
{
    H264Context *h = avc_store(job)->h;
    *width = h->mb_width;
    *height = h->mb_height;
    *stride = h->mb_stride;
    return true;
}
static AVRefStructPool **avc_picture_pool(H264Context *h, unsigned index)
{
    AVRefStructPool **pool[] = { &h->qscale_table_pool, &h->mb_type_pool, &h->motion_val_pool, &h->ref_index_pool };
    return pool[index];
}
bool vvaft_new_pool(uint64_t job, uint64_t index, uint64_t bytes, uint64_t *ok)
{
    AVRefStructPool **p = avc_picture_pool(avc_store(job)->h, index);
    *p = av_refstruct_pool_alloc(bytes, 0);
    *ok = *p != NULL;
    return true;
}
bool vvaft_free_pool(uint64_t job, uint64_t index)
{
    av_refstruct_pool_uninit(avc_picture_pool(avc_store(job)->h, index));
    return true;
}
bool vvaft_picture_inputs(uint64_t job, uint64_t *side, uint64_t *ref, uint64_t *grain)
{
    AvcFrameStore *s = avc_store(job);
    av_assert0(!s->picture->f->data[0]);
    *side = s->h->sei.common.lcevc.info != NULL;
    *ref = !!s->picture->reference;
    *grain = s->picture->needs_fg;
    return true;
}
bool vvaft_attach_side(uint64_t job, uint64_t *status)
{
    AvcFrameStore *s = avc_store(job);
    *status = ff_frame_new_side_data_from_buf(s->h->avctx, s->picture->f, AV_FRAME_DATA_LCEVC,
                                              &s->h->sei.common.lcevc.info);
    return true;
}
bool vvaft_picture_buffer(uint64_t job, uint64_t ref, uint64_t *result)
{
    AvcFrameStore *s = avc_store(job);
    s->picture->tf.f = s->picture->f;
    *result = ff_thread_get_ext_buffer(s->h->avctx, &s->picture->tf, ref ? AV_GET_BUFFER_FLAG_REF : 0);
    return true;
}
bool vvaft_grain_buffer(uint64_t job, uint64_t *result)
{
    AvcFrameStore *s = avc_store(job);
    H264Picture *p = s->picture;
    p->f_grain->format = p->f->format;
    p->f_grain->width = p->f->width;
    p->f_grain->height = p->f->height;
    *result = ff_thread_get_buffer(s->h->avctx, p->f_grain, 0);
    return true;
}
bool vvaft_hardware_buffer(uint64_t job, uint64_t *result)
{
    AvcFrameStore *s = avc_store(job);
    *result = ff_hwaccel_frame_priv_alloc(s->h->avctx, &s->picture->hwaccel_picture_private);
    return true;
}
bool vvaft_flags_pool(uint64_t job, uint64_t *present)
{
    *present = avc_store(job)->h->decode_error_flags_pool != NULL;
    return true;
}
bool vvaft_flags_buffer(uint64_t job, uint64_t *ok)
{
    AvcFrameStore *s = avc_store(job);
    s->picture->decode_error_flags = av_refstruct_pool_get(s->h->decode_error_flags_pool);
    *ok = s->picture->decode_error_flags != NULL;
    if (*ok)
        atomic_init(s->picture->decode_error_flags, 0);
    return true;
}

static bool avc_fill_frame_plane(AVFrame *f, unsigned plane, size_t samples, size_t rows, unsigned wide, int value)
{
    ptrdiff_t stride = f->linesize[plane];
    ptrdiff_t last = rows ? ((ptrdiff_t)rows - 1) * stride : 0;
    ptrdiff_t low = FFMIN(last, 0), high = FFMAX(last, 0);
    return vive_avc_frame_plane(f->data[plane] + low, high - low + (samples << wide), -low, stride,
                                samples, rows, wide, HAVE_BIGENDIAN, value);
}
bool vvaft_gray_inputs(uint64_t job, uint64_t *active, uint64_t *width, uint64_t *height, uint64_t *x, uint64_t *y)
{
    AvcFrameStore *s = avc_store(job);
    AVFrame *f = s->picture->f;
    int hshift = 0, vshift = 0;
    *active = CONFIG_GRAY && !s->h->avctx->hwaccel && (s->h->flags & AV_CODEC_FLAG_GRAY) && f->data[2];
    *width = f->width;
    *height = f->height;
    if (*active)
        av_pix_fmt_get_chroma_sub_sample(f->format, &hshift, &vshift);
    *x = hshift;
    *y = vshift;
    return true;
}
bool vvaft_neutral_plane(uint64_t job, uint64_t plane, uint64_t width, uint64_t rows)
{
    return avc_fill_frame_plane(avc_store(job)->picture->f, plane, width, rows, 0, 128);
}
bool vvaft_have_pools(uint64_t job, uint64_t *present)
{
    *present = avc_store(job)->h->qscale_table_pool != NULL;
    return true;
}
bool vvaft_table_pair(uint64_t job, uint64_t kind, uint64_t i, uint64_t *ok)
{
    AvcFrameStore *s = avc_store(job);
    H264Picture *p = s->picture;
    if (!kind) {
        p->qscale_table_base = av_refstruct_pool_get(s->h->qscale_table_pool);
        p->mb_type_base = av_refstruct_pool_get(s->h->mb_type_pool);
        *ok = p->qscale_table_base && p->mb_type_base;
    } else {
        p->motion_val_base[i] = av_refstruct_pool_get(s->h->motion_val_pool);
        p->ref_index[i] = av_refstruct_pool_get(s->h->ref_index_pool);
        *ok = p->motion_val_base[i] && p->ref_index[i];
    }
    return true;
}
bool vvaft_bind_tables(uint64_t job, uint64_t kind, uint64_t i, uint64_t offset)
{
    H264Picture *p = avc_store(job)->picture;
    if (kind)
        p->motion_val[i] = p->motion_val_base[i] + offset;
    else {
        p->mb_type = p->mb_type_base + offset;
        p->qscale_table = p->qscale_table_base + offset;
    }
    return true;
}
bool vvaft_picture_grid(uint64_t job, uint64_t w, uint64_t h, uint64_t stride)
{
    AvcFrameStore *s = avc_store(job);
    s->picture->pps = av_refstruct_ref_c(s->h->ps.pps);
    s->picture->mb_width = w;
    s->picture->mb_height = h;
    s->picture->mb_stride = stride;
    return true;
}
bool vvaft_discard_picture(uint64_t job)
{
    ff_h264_unref_picture(avc_store(job)->picture);
    return true;
}

typedef struct AvcColorFrame { AVFrame *f; const int *color; } AvcColorFrame;
bool vvaft_color_plane(uint64_t job, uint64_t plane, uint64_t samples, uint64_t rows, uint64_t wide)
{
    AvcColorFrame *s = (AvcColorFrame *)(uintptr_t)job;
    return avc_fill_frame_plane(s->f, plane, samples, rows, wide, s->color[plane]);
}
static void color_frame(AVFrame *frame, const int color[4])
{
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(frame->format);
    AvcColorFrame f = { frame, color };
    av_assert0(d->flags & AV_PIX_FMT_FLAG_PLANAR);
    av_assert0(vive_avc_frame_color((uintptr_t)&f, frame->width, frame->height, d->nb_components,
                                   d->log2_chroma_w, d->log2_chroma_h, d->comp[0].depth >= 9));
}
static int alloc_scratch_buffers(H264SliceContext *sl, int stride)
{
    AvcFrameStore s = { .sl = sl };
    uint64_t rc;
    av_assert0(vive_avc_frame_scratch((uintptr_t)&s, stride, sl->h264->mb_width, &rc));
    return (int)rc;
}
