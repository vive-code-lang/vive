/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif
#include "libavutil/intfloat.h"
#include "vive_video_identity.h"
#define VIVE_PLANE_ROWS vive_identity_rows_within
#include "vive_filter_view.h"

typedef struct IdentityEvent {
    AVFilterContext *ctx;
    AVFrame *master, *ref;
    atomic_int failed;
} IdentityEvent;

typedef struct IdentityReport {
    AVFilterContext *ctx;
    char components[256];
} IdentityReport;

static AVFilterContext *vid_ctx(uint64_t h) { return (void *)(uintptr_t)h; }
static IdentityContext *vid_priv(uint64_t h) { return vid_ctx(h)->priv; }
static IdentityEvent *vid_event(uint64_t h) { return (void *)(uintptr_t)h; }

bool vid_size_error(uint64_t h)
{
    av_log(vid_ctx(h), AV_LOG_ERROR, "Width and height of input videos must be same.\n");
    return true;
}

bool vid_alloc_scores(uint64_t h, uint64_t count)
{
    IdentityContext *s = vid_priv(h);
    s->scores = av_calloc(count, sizeof(*s->scores));
    return s->scores != NULL;
}

bool vid_alloc_row(uint64_t h, uint64_t row, uint64_t count)
{
    IdentityContext *s = vid_priv(h);
    s->scores[row] = av_calloc(count, sizeof(**s->scores));
    return s->scores[row] != NULL;
}

bool vid_free_row(uint64_t h, uint64_t row)
{
    IdentityContext *s = vid_priv(h);
    if (s->scores)
        av_freep(&s->scores[row]);
    return true;
}

bool vid_free_scores(uint64_t h)
{
    av_freep(&vid_priv(h)->scores);
    return true;
}

bool vid_sync_start(uint64_t h, uint64_t *code)
{
    *code = ff_framesync_init_dualinput(&vid_priv(h)->fs, vid_ctx(h));
    return true;
}

bool vid_copy_link(uint64_t h)
{
    AVFilterLink *out = vid_ctx(h)->outputs[0], *main = vid_ctx(h)->inputs[0];
    out->w = main->w;
    out->h = main->h;
    out->time_base = main->time_base;
    out->sample_aspect_ratio = main->sample_aspect_ratio;
    ff_filter_link(out)->frame_rate = ff_filter_link(main)->frame_rate;
    return true;
}

bool vid_sync_config(uint64_t h, uint64_t *code)
{
    *code = ff_framesync_configure(&vid_priv(h)->fs);
    return true;
}

bool vid_set_timebase(uint64_t h, uint64_t *first, uint64_t *second)
{
    AVFilterContext *ctx = vid_ctx(h);
    AVRational q = ctx->outputs[0]->time_base = vid_priv(h)->fs.time_base;
    *first = av_cmp_q(ctx->inputs[0]->time_base, q);
    *second = av_cmp_q(ctx->inputs[1]->time_base, q);
    return true;
}

bool vid_warn_timebase(uint64_t h)
{
    AVFilterContext *ctx = vid_ctx(h);
    AVRational a = ctx->inputs[0]->time_base, b = ctx->inputs[1]->time_base;
    av_log(ctx, AV_LOG_WARNING, "not matching timebases found between first input: %d/%d and second input %d/%d, results may be incorrect!\n",
           a.num, a.den, b.num, b.den);
    return true;
}

bool vid_sync_done(uint64_t h)
{
    ff_framesync_uninit(&vid_priv(h)->fs);
    return true;
}

bool vid_get_pair(uint64_t h, uint64_t *code, uint64_t *disabled, uint64_t *ref)
{
    IdentityEvent *e = vid_event(h);
    IdentityContext *s = e->ctx->priv;
    *code = ff_framesync_dualinput_get(&s->fs, &e->master, &e->ref);
    *disabled = e->ctx->is_disabled;
    *ref = e->ref != NULL;
    return true;
}

bool vid_send_frame(uint64_t h, uint64_t *code)
{
    IdentityEvent *e = vid_event(h);
    AVFrame *frame = e->master;
    e->master = NULL;
    *code = ff_filter_frame(e->ctx->outputs[0], frame);
    return true;
}

static int vid_job(AVFilterContext *ctx, void *data, int job, int jobs)
{
    IdentityContext *s = ctx->priv;
    IdentityEvent *e = data;
    if (!vive_identity_slice((uintptr_t)e, s->state, sizeof(s->state), job, jobs))
        atomic_store_explicit(&e->failed, 1, memory_order_relaxed);
    return 0;
}

bool vid_execute(uint64_t h, uint64_t jobs)
{
    IdentityEvent *e = vid_event(h);
    int rc = ff_filter_execute(e->ctx, vid_job, e, NULL, jobs);
    return rc >= 0 && !atomic_load_explicit(&e->failed, memory_order_relaxed);
}

bool vid_tile(uint64_t h, uint64_t plane, uint64_t worker, uint64_t width,
              uint64_t height, uint64_t first, uint64_t last, uint64_t wide, uint64_t msad,
              uint64_t vector, uint64_t bytes)
{
    IdentityEvent *e = vid_event(h);
    IdentityContext *s = e->ctx->priv;
    VivePlaneView a, b;
    if (!ff_vive_project_plane(&a, e->master, plane, bytes, height, VIVE_PLANE_READ) ||
        !ff_vive_project_plane(&b, e->ref, plane, bytes, height, VIVE_PLANE_READ))
        return false;
    size_t an = bytes + (height - 1) * FFABS((int64_t)a.stride);
    size_t bn = bytes + (height - 1) * FFABS((int64_t)b.stride);
    uint64_t ai = (uintptr_t)a.top - a.low + first * a.stride;
    uint64_t bi = (uintptr_t)b.top - b.low + first * b.stride;
    return vive_identity_pixels((void *)a.low, an, (void *)b.low, bn, ai, bi,
                                a.stride, b.stride, last - first, width, wide, HAVE_BIGENDIAN,
                                msad, vector, &s->scores[worker][plane]);
}

bool vid_read_score(uint64_t h, uint64_t worker, uint64_t plane, uint64_t *score)
{
    IdentityContext *s = vid_event(h)->ctx->priv;
    *score = s->scores[worker][plane];
    return true;
}

bool vid_metadata(uint64_t h, const uint8_t *key, size_t length, uint64_t label, uint64_t value)
{
    char name[128], text[128];
    snprintf(name, sizeof(name), "%.*s%c", (int)length, (const char *)key, (int)label);
    snprintf(text, sizeof(text), "%f", av_int2float(value));
    av_dict_set(&vid_event(h)->master->metadata, name, text, 0);
    return true;
}

bool vid_report_plane(uint64_t h, uint64_t label, uint64_t value)
{
    IdentityReport *report = (void *)(uintptr_t)h;
    av_strlcatf(report->components, sizeof(report->components), " %c:%f", (int)label, av_int2double(value));
    return true;
}

bool vid_report_final(uint64_t h, uint64_t avg, uint64_t low, uint64_t high)
{
    IdentityReport *report = (void *)(uintptr_t)h;
    av_log(report->ctx, AV_LOG_INFO, "%s%s average:%f min:%f max:%f\n",
           report->ctx->filter->name, report->components,
           av_int2double(avg), av_int2double(low), av_int2double(high));
    return true;
}

static int config_input_ref(AVFilterLink *link)
{
    AVFilterContext *ctx = link->dst;
    IdentityContext *s = ctx->priv;
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    const char *name = ctx->filter->name;
    uint8_t depths[4], mapping[4] = {0};
    int rgb = ff_fill_rgba_map(mapping, link->format) >= 0;
    uint64_t code;
    unsigned cpu = 0;
#if ARCH_X86 && HAVE_X86ASM
    int flags = av_get_cpu_flags();
    cpu = !!EXTERNAL_SSE2(flags) | (!!EXTERNAL_AVX2_FAST(flags) << 1) | (!!EXTERNAL_AVX512(flags) << 2);
#endif
    for (int c = 0; c < 4; c++)
        depths[c] = desc->comp[c].depth;
    return vive_identity_config((uintptr_t)ctx, s->state, sizeof(s->state), depths, sizeof(depths),
                                mapping, sizeof(mapping), (const uint8_t *)name, strlen(name),
                                ff_filter_get_nb_threads(ctx), desc->nb_components, link->w, link->h,
                                ctx->inputs[0]->w, ctx->inputs[0]->h, desc->log2_chroma_w,
                                desc->log2_chroma_h, rgb, cpu, AVERROR(EINVAL), AVERROR(ENOMEM), &code)
           ? (int)code : AVERROR_BUG;
}

static int config_output(AVFilterLink *link)
{
    uint64_t code;
    return vive_identity_output((uintptr_t)link->src, &code) ? (int)code : AVERROR_BUG;
}

static int do_identity(FFFrameSync *fs)
{
    IdentityEvent e = { .ctx = fs->parent };
    IdentityContext *s = e.ctx->priv;
    uint64_t code;
    if (!vive_identity_event((uintptr_t)&e, s->state, sizeof(s->state), &code)) {
        av_frame_free(&e.master);
        return AVERROR_BUG;
    }
    return (int)code;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    IdentityContext *s = ctx->priv;
    IdentityReport report = { .ctx = ctx };
    vive_identity_close((uintptr_t)ctx, (uintptr_t)&report, s->state, sizeof(s->state));
}
