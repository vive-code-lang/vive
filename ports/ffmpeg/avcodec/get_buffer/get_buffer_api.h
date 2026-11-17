/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_get_buffer.h>
#define GB_WORD(p) ((uint64_t)(uintptr_t)(p))
#define GB_SIGN(n) ((uint64_t)(int64_t)(n))
static inline AVCodecContext *gb_context(uint64_t p) { return (AVCodecContext *)(uintptr_t)p; }
static inline AVFrame *gb_frame(uint64_t p) { return (AVFrame *)(uintptr_t)p; }
static inline FramePool *gb_pool(uint64_t p) { return (FramePool *)(uintptr_t)p; }
static inline AVBufferRef *gb_ref(uint64_t p) { return (AVBufferRef *)(uintptr_t)p; }
static inline AVHWFramesContext *gb_hardware(uint64_t p) { return (AVHWFramesContext *)gb_ref(p)->data; }

static void gb_free_storage(AVRefStructOpaque opaque, void *p)
{ uint64_t result; av_assert0(vive_gb_dispose(GB_WORD(p), &result)); }
bool ff_vive_gb_pool_new(uint64_t *raw)
{ *raw = GB_WORD(av_refstruct_alloc_ext(sizeof(FramePool), 0, NULL, gb_free_storage)); return true; }
bool ff_vive_gb_pool_drop(uint64_t raw)
{ FramePool *p = gb_pool(raw); av_refstruct_unref(&p); return true; }
bool ff_vive_gb_cache(uint64_t ctx, uint64_t *pool)
{ *pool = GB_WORD(gb_context(ctx)->internal->pool); return true; }
bool ff_vive_gb_cache_store(uint64_t ctx, uint64_t pool)
{
    FramePool **slot = &gb_context(ctx)->internal->pool;
    av_refstruct_unref(slot); *slot = gb_pool(pool);
    return true;
}
bool ff_vive_gb_pool_shape(uint64_t raw, uint64_t *fmt, uint64_t *w, uint64_t *h, uint64_t *ch, uint64_t *n)
{
    const FramePool *p = gb_pool(raw);
    *fmt = GB_SIGN(p->format); *w = GB_SIGN(p->width); *h = GB_SIGN(p->height);
    *ch = GB_SIGN(p->channels); *n = GB_SIGN(p->samples); return true;
}
bool ff_vive_gb_video_shape(uint64_t raw, uint64_t fmt, uint64_t w, uint64_t h)
{ FramePool *p = gb_pool(raw); p->format = fmt; p->width = w; p->height = h; return true; }
bool ff_vive_gb_audio_shape(uint64_t raw, uint64_t fmt, uint64_t ch, uint64_t samples, uint64_t planes)
{ FramePool *p = gb_pool(raw); p->format = fmt; p->channels = ch; p->samples = samples; p->planes = planes; return true; }
bool ff_vive_gb_terminate_plane(uint64_t pool, uint64_t i) { av_buffer_pool_uninit(&gb_pool(pool)->pools[i]); return true; }
bool ff_vive_gb_aligned(uint64_t ctx, uint64_t pool, uint64_t width, uint64_t height, uint64_t *w, uint64_t *h)
{
    int x = (int)width, y = (int)height;
    avcodec_align_dimensions2(gb_context(ctx), &x, &y, gb_pool(pool)->stride_align);
    *w = GB_SIGN(x); *h = GB_SIGN(y); return true;
}
bool ff_vive_gb_line_plan(uint64_t raw, uint64_t f, uint64_t width, uint64_t *next, uint64_t *status)
{
    FramePool *p = gb_pool(f);
    int *lines = p->linesize, *align = p->stride_align;
    int rc = av_image_fill_linesizes(lines, gb_context(raw)->pix_fmt, (int)width);
    *status = GB_SIGN(rc); *next = 0;
    return rc < 0 || vive_gb_width((unsigned)width, lines[0], lines[1], lines[2], lines[3],
                                  align[0], align[1], align[2], align[3], next);
}
bool ff_vive_gb_sizes(uint64_t raw, uint64_t f, uint64_t h, uint64_t *a, uint64_t *b, uint64_t *c, uint64_t *d, uint64_t *status)
{
    const int *line = gb_pool(f)->linesize;
    ptrdiff_t pitch[4] = {line[0], line[1], line[2], line[3]};
    size_t size[4] = {0};
    *status = GB_SIGN(av_image_fill_plane_sizes(size, gb_context(raw)->pix_fmt, (int)h, pitch));
    *a = size[0]; *b = size[1]; *c = size[2]; *d = size[3]; return true;
}
bool ff_vive_gb_create_plane(uint64_t raw, uint64_t index, uint64_t size, uint64_t *ok)
{
    FramePool *p = gb_pool(raw);
    p->pools[index] = av_buffer_pool_init(size, CONFIG_MEMORY_POISONING ? NULL : av_buffer_allocz);
    *ok = !!p->pools[index]; return true;
}
bool ff_vive_gb_video_padding(uint64_t *size) { *size = 16 + STRIDE_ALIGN - 1; return true; }
bool ff_vive_gb_sample_size(uint64_t p, uint64_t channels, uint64_t samples, uint64_t format, uint64_t *line, uint64_t *status)
{
    int *stride = &gb_pool(p)->linesize[0];
    *status = GB_SIGN(av_samples_get_buffer_size(stride, channels, samples, (enum AVSampleFormat)format, 0));
    *line = GB_SIGN(*stride); return true;
}
bool ff_vive_gb_planar(uint64_t fmt, uint64_t *yes) { *yes = av_sample_fmt_is_planar((enum AVSampleFormat)fmt); return true; }
bool ff_vive_gb_error(uint64_t invalid, uint64_t *code)
{ *code = GB_SIGN(invalid ? AVERROR(EINVAL) : AVERROR(ENOMEM)); return true; }
bool ff_vive_gb_nomem(uint64_t *code) { *code = GB_SIGN(AVERROR(ENOMEM)); return true; }
bool ff_vive_gb_dimensions(uint64_t ctx, uint64_t raw, uint64_t *kind, uint64_t *fmt, uint64_t *w,
                           uint64_t *h, uint64_t *channels, uint64_t *samples)
{
    const AVFrame *f = gb_frame(raw);
    *kind = (unsigned)gb_context(ctx)->codec_type; *fmt = GB_SIGN(f->format);
    *w = GB_SIGN(f->width); *h = GB_SIGN(f->height); *channels = GB_SIGN(f->ch_layout.nb_channels);
    *samples = GB_SIGN(f->nb_samples); return true;
}
bool ff_vive_gb_fixed_planes(uint64_t *n) { *n = AV_NUM_DATA_POINTERS; return true; }
bool ff_vive_gb_inline_data(uint64_t raw) { AVFrame *f = gb_frame(raw); f->extended_data = f->data; return true; }
bool ff_vive_gb_extra_count(uint64_t raw, uint64_t *n) { *n = GB_SIGN(gb_frame(raw)->nb_extended_buf); return true; }
bool ff_vive_gb_new_views(uint64_t n, uint64_t *table) { *table = GB_WORD(av_calloc(n, sizeof(uint8_t *))); return true; }
bool ff_vive_gb_new_refs(uint64_t n, uint64_t *table) { *table = GB_WORD(av_calloc(n, sizeof(AVBufferRef *))); return true; }
bool ff_vive_gb_free_views(uint64_t raw) { av_free((void *)(uintptr_t)raw); return true; }
bool ff_vive_gb_publish_extra(uint64_t raw, uint64_t views, uint64_t refs, uint64_t count)
{
    AVFrame *f = gb_frame(raw);
    f->extended_data = (uint8_t **)(uintptr_t)views; f->extended_buf = (AVBufferRef **)(uintptr_t)refs;
    f->nb_extended_buf = count; return true;
}
bool ff_vive_gb_audio_planes(uint64_t raw, uint64_t *n) { *n = GB_SIGN(gb_pool(raw)->planes); return true; }
bool ff_vive_gb_frame_line(uint64_t f, uint64_t p, uint64_t i)
{ gb_frame(f)->linesize[i] = gb_pool(p)->linesize[i]; return true; }
bool ff_vive_gb_buffer_slot(uint64_t p, uint64_t i, uint64_t *yes) { *yes = !!gb_pool(p)->pools[i]; return true; }
bool ff_vive_gb_get_ref(uint64_t p, uint64_t i, uint64_t *ref)
{ *ref = GB_WORD(av_buffer_pool_get(gb_pool(p)->pools[i])); return true; }
bool ff_vive_gb_audio_fixed(uint64_t raw, uint64_t i, uint64_t ref)
{
    AVFrame *f = gb_frame(raw);
    f->buf[i] = gb_ref(ref);
    if (f->buf[i]) f->extended_data[i] = f->data[i] = f->buf[i]->data;
    return true;
}
bool ff_vive_gb_audio_extra(uint64_t raw, uint64_t i, uint64_t plane, uint64_t ref)
{
    AVFrame *f = gb_frame(raw);
    f->extended_buf[i] = gb_ref(ref);
    if (f->extended_buf[i]) f->extended_data[plane] = f->extended_buf[i]->data;
    return true;
}
bool ff_vive_gb_video_fixed(uint64_t raw, uint64_t i, uint64_t ref)
{
    AVFrame *f = gb_frame(raw); f->buf[i] = gb_ref(ref);
    if (f->buf[i]) f->data[i] = f->buf[i]->data;
    return true;
}
bool ff_vive_gb_occupied(uint64_t raw, uint64_t i, uint64_t *yes) { *yes = !!gb_frame(raw)->data[i]; return true; }
bool ff_vive_gb_clear_views(uint64_t raw)
{ AVFrame *f = gb_frame(raw); memset(f->data, 0, sizeof(f->data)); return true; }
bool ff_vive_gb_clear_plane(uint64_t raw, uint64_t i)
{ AVFrame *f = gb_frame(raw); f->data[i] = NULL; f->linesize[i] = 0; return true; }
bool ff_vive_gb_fail_frame(uint64_t raw) { av_frame_unref(gb_frame(raw)); return true; }
bool ff_vive_gb_log_occupied(uint64_t raw)
{ av_log(gb_context(raw), AV_LOG_ERROR, "pic->data[*]!=NULL in avcodec_default_get_buffer\n"); return true; }
bool ff_vive_gb_trace(uint64_t ctx, uint64_t frame, uint64_t video)
{
    AVCodecContext *s = gb_context(ctx);
    if (s->debug & FF_DEBUG_BUFFERS)
        av_log(s, AV_LOG_DEBUG, video ? "default_get_buffer called on pic %p\n" : "default_get_buffer called on frame %p",
               gb_frame(frame));
    return true;
}
bool ff_vive_gb_hw(uint64_t ctx, uint64_t *ref) { *ref = GB_WORD(gb_context(ctx)->hw_frames_ctx); return true; }
bool ff_vive_gb_hw_buffer(uint64_t ref, uint64_t frame, uint64_t *status)
{ *status = GB_SIGN(av_hwframe_get_buffer(gb_ref(ref), gb_frame(frame), 0)); return true; }
bool ff_vive_gb_hw_pool_size(uint64_t ref, uint64_t *fixed)
{ *fixed = GB_SIGN(gb_hardware(ref)->initial_pool_size); return true; }
bool ff_vive_gb_hw_warned(uint64_t ctx, uint64_t *warned)
{ *warned = gb_context(ctx)->internal->warned_on_failed_allocation_from_fixed_pool; return true; }
bool ff_vive_gb_warn_hw_formats(uint64_t ctx, uint64_t ref)
{
    AVHWFramesContext *frames = gb_hardware(ref);
    av_log(gb_context(ctx), AV_LOG_WARNING, "Failed to allocate a %s/%s frame from a fixed pool of hardware frames.\n",
           av_get_pix_fmt_name(frames->format), av_get_pix_fmt_name(frames->sw_format));
    return true;
}
bool ff_vive_gb_warn_hw_size(uint64_t ctx, uint64_t ref)
{
    AVCodecContext *s = gb_context(ctx);
    av_log(s, AV_LOG_WARNING, "Consider setting extra_hw_frames to a larger value (currently set to %d, giving a pool size of %d).\n",
           s->extra_hw_frames, gb_hardware(ref)->initial_pool_size);
    return true;
}
bool ff_vive_gb_mark_warned(uint64_t ctx)
{ gb_context(ctx)->internal->warned_on_failed_allocation_from_fixed_pool = 1; return true; }
bool ff_vive_gb_coded_dimensions(uint64_t ctx, uint64_t raw)
{ AVCodecContext *s = gb_context(ctx); AVFrame *f = gb_frame(raw); f->width = s->coded_width; f->height = s->coded_height; return true; }

int avcodec_default_get_buffer2(AVCodecContext *s, AVFrame *f, int flags)
{ uint64_t status; av_assert0(vive_gb_get(GB_WORD(s), GB_WORD(f), &status)); return (int)status; }
