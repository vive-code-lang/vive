/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_SNOW_CONTEXT_LOCAL
#include VIVE_SNOW_CONTEXT_LOCAL
#else
#include "snow_context.h"
#endif

static SnowContext *sctx(uint64_t job)
{
    return (SnowContext *)(uintptr_t)job;
}

static AVFrame **sctx_frame(uint64_t job, unsigned slot)
{
    SnowContext *s = sctx(job);
    if (slot < MAX_REF_FRAMES) return &s->last_picture[slot];
    return slot == MAX_REF_FRAMES ? &s->mconly_picture : &s->current_picture;
}

bool ff_vive_sctx_bind(uint64_t job, uint64_t refs, uint64_t levels)
{
    SnowContext *s = sctx(job);
    s->max_ref_frames = refs;
    s->spatial_decomposition_count = levels;
    ff_videodsp_init(&s->vdsp, 8);
    ff_dwt_init(&s->dwt);
    init_qpel(s);
#define SCTX_HALF(DX,DY,SIDE,IDX) s->hdsp.put_pixels_tab[IDX][DY/4+DX/8] = \
    s->hdsp.put_no_rnd_pixels_tab[IDX][DY/4+DX/8] = mc_block_hpel ## DX ## DY ## SIDE
#define SCTX_PAIR(X,Y) SCTX_HALF(X,Y,16,0); SCTX_HALF(X,Y,8,1)
    SCTX_PAIR(0,0); SCTX_PAIR(8,0); SCTX_PAIR(0,8); SCTX_PAIR(8,8);
#undef SCTX_PAIR
#undef SCTX_HALF
    return true;
}

bool ff_vive_sctx_memory(uint64_t job, uint64_t slot, uint64_t count, uint64_t multiple,
                         uint64_t release, uint64_t *ok)
{
    SnowContext *s = sctx(job);
    switch (slot) {
#define SCTX_ARRAY(ID, NAME) case ID: \
        if (release) { av_freep(&s->NAME); *ok = 1; } \
        else { s->NAME = av_calloc(count, multiple * sizeof(*s->NAME)); *ok = !!s->NAME; } break
    SCTX_ARRAY(0, spatial_idwt_buffer); SCTX_ARRAY(1, spatial_dwt_buffer);
    SCTX_ARRAY(2, temp_dwt_buffer); SCTX_ARRAY(3, temp_idwt_buffer);
    SCTX_ARRAY(4, run_buffer); SCTX_ARRAY(5, block); SCTX_ARRAY(6, scratchbuf);
#undef SCTX_ARRAY
    }
    return true;
}

bool ff_vive_sctx_frame_alloc(uint64_t job, uint64_t slot, uint64_t *ok)
{
    AVFrame **frame = sctx_frame(job, slot);
    *frame = av_frame_alloc();
    *ok = !!*frame;
    return true;
}

bool ff_vive_sctx_frame_release(uint64_t job, uint64_t slot)
{
    av_frame_free(sctx_frame(job, slot));
    return true;
}

bool ff_vive_sctx_static(uint64_t job)
{
    static AVOnce once = AV_ONCE_INIT;
    ff_thread_once(&once, snow_static_init);
    return true;
}

bool ff_vive_sctx_block_shape(uint64_t job, uint64_t w, uint64_t h)
{
    SnowContext *s = sctx(job);
    s->b_width = w;
    s->b_height = h;
    return true;
}

bool ff_vive_sctx_frame_at(uint64_t job, uint64_t slot, uint64_t *frame)
{
    *frame = (uintptr_t)*sctx_frame(job, slot);
    return true;
}

bool ff_vive_sctx_set_frame(uint64_t job, uint64_t slot, uint64_t frame)
{
    *sctx_frame(job, slot) = (AVFrame *)(uintptr_t)frame;
    return true;
}

bool ff_vive_sctx_clear_pixels(uint64_t frame)
{
    av_frame_unref((AVFrame *)(uintptr_t)frame);
    return true;
}

bool ff_vive_sctx_frame_bits(uint64_t frame, uint64_t *exists, uint64_t *key)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    *exists = !!f->data[0];
    *key = !!(f->flags & AV_FRAME_FLAG_KEY);
    return true;
}

bool ff_vive_sctx_key_frame(uint64_t frame, uint64_t key)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->flags = (f->flags & ~AV_FRAME_FLAG_KEY) | (key ? AV_FRAME_FLAG_KEY : 0);
    return true;
}

bool ff_vive_sctx_ref_count(uint64_t job, uint64_t count)
{
    sctx(job)->ref_frames = count;
    return true;
}

bool ff_vive_sctx_missing(uint64_t job)
{
    av_log(sctx(job)->avctx, AV_LOG_ERROR, "No reference frames\n");
    return true;
}

bool ff_vive_sctx_band_release(uint64_t job, uint64_t p, uint64_t level, uint64_t orientation)
{
    av_freep(&sctx(job)->plane[p].band[level][orientation].x_coeff);
    return true;
}

bool ff_vive_sctx_scratch(uint64_t job, uint64_t count, uint64_t *ok)
{
    return ff_vive_sctx_memory(job, 6, count, 1, 0, ok);
}

bool ff_vive_sctx_plane(uint64_t job, uint64_t p, uint64_t w, uint64_t h)
{
    Plane *plane = &sctx(job)->plane[p];
    plane->width = w;
    plane->height = h;
    return true;
}

bool ff_vive_sctx_subband(uint64_t job, uint64_t p, uint64_t level, uint64_t o, uint64_t w, uint64_t h,
                          uint64_t stride, uint64_t line, uint64_t x, uint64_t y, uint64_t offset,
                          uint64_t coeffs, uint64_t *ok)
{
    SnowContext *s = sctx(job);
    SubBand *b = &s->plane[p].band[level][o];
    b->buf = s->spatial_dwt_buffer + offset;
    b->ibuf = s->spatial_idwt_buffer + offset;
    b->level = level;
    b->width = w;
    b->height = h;
    b->stride = stride;
    b->stride_line = line;
    b->buf_x_offset = x;
    b->buf_y_offset = y;
    if (level) b->parent = &s->plane[p].band[level-1][o];
    av_freep(&b->x_coeff);
    b->x_coeff = av_calloc(coeffs, sizeof(*b->x_coeff));
    *ok = !!b->x_coeff;
    return true;
}
bool ff_vive_sctx_reset_model(uint64_t job, uint64_t p, uint64_t level, uint64_t o)
{
    SnowContext *s=sctx(job);
    if (p < 3) {
        SubBand *b=&s->plane[p].band[level][o];
        return vive_snow_seed_model((uint8_t *)b->state,sizeof(b->state));
    }
    if (!o) return vive_snow_seed_model(s->header_state,sizeof(s->header_state));
    return vive_snow_seed_model((uint8_t *)s->block_state,sizeof(s->block_state));
}

static void ff_vive_sctx_scales(void)
{ av_assert0(vive_snow_reference_scales((uint8_t *)ff_scale_mv_ref,sizeof(ff_scale_mv_ref),MAX_REF_FRAMES,HAVE_BIGENDIAN)); }
static void ff_vive_sctx_reset(SnowContext *s)
{ av_assert0(vive_snow_reset_models((uintptr_t)s,MAX_DECOMPOSITIONS)); }
static int ff_vive_sctx_blocks(SnowContext *s)
{ uint64_t ret; av_assert0(vive_snow_blocks((uintptr_t)s,s->avctx->width,s->avctx->height,s->block_max_depth,AVERROR(ENOMEM),&ret)); return (int32_t)ret; }
static int ff_vive_sctx_init(AVCodecContext *avctx)
{
    SnowContext *s=avctx->priv_data; uint64_t ret; s->avctx=avctx;
    av_assert0(vive_snow_initialize((uintptr_t)s,avctx->width,avctx->height,MAX_REF_FRAMES,AVERROR(ENOMEM),&ret));
    return (int32_t)ret;
}
static int ff_vive_sctx_headers(AVCodecContext *avctx)
{
    SnowContext *s=avctx->priv_data; uint64_t ret;
    int stride=s->scratchbuf ? 0 : s->current_picture->linesize[0];
    av_assert0(vive_snow_subbands((uintptr_t)s,avctx->width,avctx->height,stride,
                                 !!s->scratchbuf,s->nb_planes,s->spatial_decomposition_count,
                                 s->chroma_h_shift,s->chroma_v_shift,AVERROR(ENOMEM),&ret));
    return (int32_t)ret;
}
static int ff_vive_sctx_prepare(SnowContext *s)
{
    uint64_t ret; av_assert0(vive_snow_prepare_references((uintptr_t)s,s->max_ref_frames,MAX_REF_FRAMES+1,
                                                         s->keyframe,AVERROR_INVALIDDATA,&ret)); return (int32_t)ret;
}
static void ff_vive_sctx_end(SnowContext *s)
{ av_assert0(vive_snow_shutdown((uintptr_t)s,MAX_REF_FRAMES,MAX_PLANES,MAX_DECOMPOSITIONS)); }
