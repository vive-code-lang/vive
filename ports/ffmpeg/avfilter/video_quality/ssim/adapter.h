/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif
#include "video_ssim.h"

typedef struct ViveSSIM {
    AVFilterContext *ctx;
    AVFrame *main, *ref;
    double means[4];
    char summary[256];
    atomic_int failed;
} ViveSSIM;

static ViveSSIM *vss(uint64_t host) { return (ViveSSIM *)(uintptr_t)host; }
static SSIMContext *vss_state(uint64_t host) { return vss(host)->ctx->priv; }
#define VSS_READ(p) (const uint8_t *)(p), sizeof(p)
#define VSS_EDIT(p) (uint8_t *)(p), sizeof(p)

static int do_ssim(FFFrameSync *fs);
bool vss_stdout(uint64_t h) { vss_state(h)->stats_file = stdout; return true; }
bool vss_open(uint64_t h, uint64_t *code)
{
    SSIMContext *s = vss_state(h);
    s->stats_file = avpriv_fopen_utf8(s->stats_file_str, "w");
    *code = 0;
    if (!s->stats_file) {
        int err = AVERROR(errno);
        av_log(vss(h)->ctx, AV_LOG_ERROR, "Could not open stats file %s: %s\n", s->stats_file_str, av_err2str(err));
        *code = err;
    }
    return true;
}
bool vss_install_event(uint64_t h) { vss_state(h)->fs.on_event = do_ssim; return true; }
bool vss_mismatch(uint64_t h)
{
    av_log(vss(h)->ctx, AV_LOG_ERROR, "Width and height of input videos must be same.\n");
    return true;
}
bool vss_directory(uint64_t h, uint64_t kind, uint64_t count)
{
    SSIMContext *s = vss_state(h);
    if (kind) return (s->score = av_calloc(count, sizeof(*s->score))) != NULL;
    return (s->temp = av_calloc(count, sizeof(*s->temp))) != NULL;
}
bool vss_reserve(uint64_t h, uint64_t kind, uint64_t i, uint64_t count, uint64_t width)
{
    SSIMContext *s = vss_state(h);
    if (kind) return (s->score[i] = av_calloc(count, width)) != NULL;
    return (s->temp[i] = av_calloc(count, width)) != NULL;
}
bool vss_release(uint64_t h, uint64_t kind, uint64_t i)
{
    SSIMContext *s = vss_state(h);
    if (kind) av_freep(&s->score[i]);
    else av_freep(&s->temp[i]);
    return true;
}
bool vss_free_table(uint64_t h, uint64_t kind)
{
    SSIMContext *s = vss_state(h);
    if (kind) av_freep(&s->score);
    else av_freep(&s->temp);
    return true;
}
bool vss_close(uint64_t h) { fclose(vss_state(h)->stats_file); return true; }
bool vss_uninit_sync(uint64_t h) { ff_framesync_uninit(&vss_state(h)->fs); return true; }
bool vss_init_sync(uint64_t h, uint64_t *code)
{
    *code = ff_framesync_init_dualinput(&vss_state(h)->fs, vss(h)->ctx);
    return true;
}
bool vss_copy_timing(uint64_t h)
{
    AVFilterContext *ctx = vss(h)->ctx;
    AVFilterLink *in = ctx->inputs[0], *out = ctx->outputs[0];
    out->w = in->w;
    out->h = in->h;
    out->time_base = in->time_base;
    out->sample_aspect_ratio = in->sample_aspect_ratio;
    ff_filter_link(out)->frame_rate = ff_filter_link(in)->frame_rate;
    return true;
}
bool vss_configure_sync(uint64_t h, uint64_t *code)
{
    *code = ff_framesync_configure(&vss_state(h)->fs);
    return true;
}
bool vss_clock(uint64_t h, uint64_t *different)
{
    AVFilterContext *ctx = vss(h)->ctx;
    AVRational tb = ctx->outputs[0]->time_base = vss_state(h)->fs.time_base;
    *different = av_cmp_q(ctx->inputs[0]->time_base, tb) || av_cmp_q(ctx->inputs[1]->time_base, tb);
    return true;
}
bool vss_warn_clock(uint64_t h)
{
    AVFilterContext *ctx = vss(h)->ctx;
    AVRational a = ctx->inputs[0]->time_base, b = ctx->inputs[1]->time_base;
    av_log(ctx, AV_LOG_WARNING, "not matching timebases found between first input: %d/%d and second input %d/%d, results may be incorrect!\n",
           a.num, a.den, b.num, b.den);
    return true;
}
bool vss_frames(uint64_t h, uint64_t *code, uint64_t *disabled, uint64_t *ref, uint64_t *warn)
{
    ViveSSIM *v = vss(h);
    *code = ff_framesync_dualinput_get(&vss_state(h)->fs, &v->main, &v->ref);
    *disabled = v->ctx->is_disabled;
    *ref = v->ref != NULL;
    *warn = v->main && v->ref && v->main->color_range != v->ref->color_range;
    return true;
}
bool vss_warn_color(uint64_t h)
{
    ViveSSIM *v = vss(h);
    av_log(v->ctx, AV_LOG_WARNING, "master and reference frames use different color ranges (%s != %s)\n",
           av_color_range_name(v->main->color_range), av_color_range_name(v->ref->color_range));
    return true;
}
bool vss_channel(uint64_t h, uint64_t c, uint64_t index, uint64_t jobs)
{
    ViveSSIM *v = vss(h);
    SSIMContext *s = vss_state(h);
    AVBufferRef *a = av_frame_get_plane_buffer(v->main, c);
    AVBufferRef *b = av_frame_get_plane_buffer(v->ref, c);
    size_t bytes = 2 * ((s->planewidth[0] >> 2) + 3) * 4 * (s->max > 255 ? sizeof(int64_t) : sizeof(int));
    uint64_t result;
    if (!a || !b || !vive_video_ssim_plane(a->data, a->size, b->data, b->size, (uint8_t *)s->temp[index], bytes,
                                           v->main->data[c] - a->data, v->ref->data[c] - b->data,
                                           v->main->linesize[c], v->ref->linesize[c], s->planewidth[c],
                                           s->planeheight[c], s->max, index, jobs, s->sum_pair,
                                           s->end_four, HAVE_BIGENDIAN, &result))
        return false;
    s->score[index][c] = av_int2double(result);
    return true;
}
static int ssim_job(AVFilterContext *ctx, void *arg, int index, int jobs)
{
    ViveSSIM *v = arg;
    SSIMContext *s = ctx->priv;
    if (!vive_video_ssim_job((uintptr_t)v, index, jobs, s->nb_components)) {
        atomic_store(&v->failed, 1);
        return AVERROR_BUG;
    }
    return 0;
}
bool vss_execute(uint64_t h, uint64_t jobs)
{
    ViveSSIM *v = vss(h);
    ff_filter_execute(v->ctx, ssim_job, v, NULL, jobs);
    return !atomic_load(&v->failed);
}
bool vss_add_row(uint8_t *means, size_t size, uint64_t h, uint64_t job)
{
    SSIMContext *s = vss_state(h);
    return vive_video_ssim_scores((const uint8_t *)s->score[job], s->nb_components * sizeof(double),
                                  means, size, s->nb_components, HAVE_BIGENDIAN);
}
bool vss_meta(uint64_t h, uint64_t key, uint64_t letter, uint64_t bits)
{
    static const char *const keys[] = {"lavfi.ssim.", "lavfi.ssim.All", "lavfi.ssim.dB"};
    set_meta(&vss(h)->main->metadata, keys[key], letter, av_int2float(bits));
    return true;
}
bool vss_stats_begin(uint64_t h, uint64_t n)
{
    fprintf(vss_state(h)->stats_file, "n:%"PRId64" ", (int64_t)n);
    return true;
}
bool vss_stats_value(uint64_t h, uint64_t c, uint64_t value)
{
    fprintf(vss_state(h)->stats_file, "%c:%f ", (int)c, av_int2double(value));
    return true;
}
bool vss_stats_end(uint64_t h, uint64_t score, uint64_t db)
{
    fprintf(vss_state(h)->stats_file, "All:%f (%f)\n", av_int2double(score), av_int2double(db));
    return true;
}
bool vss_commit(uint64_t h, uint64_t frames, uint64_t total)
{
    SSIMContext *s = vss_state(h);
    s->nb_frames = frames;
    s->ssim_total = av_int2double(total);
    return true;
}
bool vss_forward(uint64_t h, uint64_t *code)
{
    ViveSSIM *v = vss(h);
    *code = ff_filter_frame(v->ctx->outputs[0], v->main);
    return true;
}
bool vss_discard(uint64_t h) { av_frame_free(&vss(h)->main); return true; }
bool vss_summary_component(uint64_t h, uint64_t ch, uint64_t mean, uint64_t db)
{
    ViveSSIM *v = vss(h);
    av_strlcatf(v->summary, sizeof(v->summary), " %c:%f (%f)", (int)ch, av_int2double(mean), av_int2double(db));
    return true;
}
bool vss_summary_end(uint64_t h, uint64_t mean, uint64_t db)
{
    ViveSSIM *v = vss(h);
    av_log(v->ctx, AV_LOG_INFO, "SSIM%s All:%f (%f)\n", v->summary, av_int2double(mean), av_int2double(db));
    return true;
}
static av_cold int init(AVFilterContext *ctx)
{
    SSIMContext *s = ctx->priv;
    ViveSSIM v = { .ctx = ctx };
    int kind = !s->stats_file_str ? 0 : !strcmp(s->stats_file_str, "-") ? 1 : 2;
    uint64_t code;
    return vive_video_ssim_init((uintptr_t)&v, kind, &code) ? (int)code : AVERROR_BUG;
}
static int config_input_ref(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    SSIMContext *s = ctx->priv;
    ViveSSIM v = { .ctx = ctx };
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(in->format);
    uint64_t code;
    s->nb_threads = ff_filter_get_nb_threads(ctx);
    s->nb_components = desc->nb_components;
    s->is_rgb = ff_fill_rgba_map(s->rgba_map, in->format) >= 0;
    s->max = (1 << desc->comp[0].depth) - 1;
#if ARCH_X86 && HAVE_X86ASM
    int flags = av_get_cpu_flags();
    s->sum_pair = (ARCH_X86_64 && EXTERNAL_SSSE3(flags)) || EXTERNAL_XOP(flags);
    s->end_four = EXTERNAL_SSE4(flags) != 0;
#endif
    return vive_video_ssim_config(VSS_EDIT(s->planewidth), VSS_EDIT(s->planeheight), VSS_EDIT(s->coefs),
                                  VSS_EDIT(s->comps), (uintptr_t)&v, ctx->inputs[0]->w, ctx->inputs[0]->h,
                                  in->w, in->h, desc->log2_chroma_w, desc->log2_chroma_h, s->nb_components,
                                  s->is_rgb, desc->comp[0].depth, s->nb_threads, AVERROR(ENOMEM),
                                  AVERROR(EINVAL), HAVE_BIGENDIAN, &code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    ViveSSIM v = { .ctx = out->src };
    uint64_t code;
    return vive_video_ssim_output((uintptr_t)&v, &code) ? (int)code : AVERROR_BUG;
}
static int do_ssim(FFFrameSync *fs)
{
    ViveSSIM v = { .ctx = fs->parent };
    SSIMContext *s = fs->parent->priv;
    uint64_t code;
    return vive_video_ssim_event(VSS_READ(s->planewidth), VSS_READ(s->planeheight), VSS_READ(s->coefs),
                                 VSS_READ(s->rgba_map), VSS_READ(s->comps), VSS_EDIT(v.means), VSS_EDIT(s->ssim),
                                 (uintptr_t)&v, s->nb_components, s->nb_threads, s->is_rgb, !!s->stats_file,
                                 s->nb_frames, HAVE_BIGENDIAN, av_double2int(s->ssim_total), AVERROR_BUG, &code) ?
        (int)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx) { return ff_framesync_activate(&((SSIMContext *)ctx->priv)->fs); }
static av_cold void uninit(AVFilterContext *ctx)
{
    ViveSSIM v = { .ctx = ctx };
    SSIMContext *s = ctx->priv;
    vive_video_ssim_release(VSS_READ(s->ssim), VSS_READ(s->rgba_map), VSS_READ(s->comps), (uintptr_t)&v,
                            s->nb_components, s->nb_threads, s->is_rgb, s->nb_frames, av_double2int(s->ssim_total),
                            !!s->score, !!s->temp, s->stats_file && s->stats_file != stdout, HAVE_BIGENDIAN);
}
#undef VSS_EDIT
#undef VSS_READ
