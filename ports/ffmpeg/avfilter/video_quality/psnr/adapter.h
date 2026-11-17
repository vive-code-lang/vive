/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "psnr.h"

typedef struct PSNRFrameJob {
    AVFilterContext *ctx;
    AVFrame *main, *ref;
    atomic_bool failed;
    char summary[256];
} PSNRFrameJob;

static AVFilterContext *vps_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static PSNRFrameJob *vps_job(uint64_t raw) { return (PSNRFrameJob *)(uintptr_t)raw; }
static PSNRContext *vps_state(uint64_t raw) { return vps_ctx(raw)->priv; }
static PSNRContext *vps_frame_state(uint64_t raw) { return vps_job(raw)->ctx->priv; }
static int do_psnr(FFFrameSync *fs);

bool vps_bad_version(uint64_t ctx)
{
    av_log(vps_ctx(ctx), AV_LOG_ERROR, "stats_add_max was specified but stats_version < 2.\n");
    return true;
}

bool vps_start_file(uint64_t ctx, uint64_t use_stdout, uint64_t *code)
{
    PSNRContext *s = vps_state(ctx);
    *code = 0;
    s->stats_file = use_stdout ? stdout : avpriv_fopen_utf8(s->stats_file_str, "w");
    if (!s->stats_file) {
        int err = AVERROR(errno);
        av_log(vps_ctx(ctx), AV_LOG_ERROR, "Could not open stats file %s: %s\n", s->stats_file_str, av_err2str(err));
        *code = err;
    }
    return true;
}

bool vps_set_event(uint64_t ctx)
{
    vps_state(ctx)->fs.on_event = do_psnr;
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    PSNRContext *s = ctx->priv;
    const char *path = s->stats_file_str ? s->stats_file_str : "";
    uint64_t code;
    return vive_psnr_open((uintptr_t)ctx, s->measure, sizeof(s->measure), (const uint8_t *)path, strlen(path),
                          s->stats_file_str != NULL, s->stats_version, s->stats_add_max, AVERROR(EINVAL), &code)
           ? (int)code : AVERROR_BUG;
}

bool vps_bad_size(uint64_t ctx)
{
    av_log(vps_ctx(ctx), AV_LOG_ERROR, "Width and height of input videos must be same.\n");
    return true;
}

bool vps_layout(uint64_t ctx)
{
    AVFilterLink *link = vps_ctx(ctx)->inputs[1];
    PSNRContext *s = vps_state(ctx);
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(link->format);
    uint8_t map[4] = { 0 };
    uint8_t depths[4] = { desc->comp[0].depth, desc->comp[1].depth, desc->comp[2].depth, desc->comp[3].depth };
    int rgb = ff_fill_rgba_map(map, link->format) >= 0;
    return vive_psnr_geometry(s->measure, sizeof(s->measure), depths, sizeof(depths), map, sizeof(map),
                              desc->nb_components, link->w, link->h, desc->log2_chroma_w,
                              desc->log2_chroma_h, rgb);
}

bool vps_table(uint64_t ctx, uint64_t threads)
{
    PSNRContext *s = vps_state(ctx);
    s->score = av_calloc(threads, sizeof(*s->score));
    return s->score != NULL;
}

bool vps_allocate_scores(uint64_t ctx, uint64_t worker, uint64_t count)
{
    PSNRContext *s = vps_state(ctx);
    s->score[worker] = av_calloc(count, sizeof(*s->score[worker]));
    return s->score[worker] != NULL;
}

static int config_input_ref(AVFilterLink *inlink)
{
    AVFilterContext *ctx = inlink->dst;
    AVFilterLink *master = ctx->inputs[0];
    PSNRContext *s = ctx->priv;
    uint64_t code;
    s->nb_threads = ff_filter_get_nb_threads(ctx);
    return vive_psnr_reference((uintptr_t)ctx, master->w, master->h, inlink->w, inlink->h, s->nb_threads,
                               av_pix_fmt_desc_get(inlink->format)->nb_components, AVERROR(EINVAL),
                               AVERROR(ENOMEM), &code) ? (int)code : AVERROR_BUG;
}

bool vps_sync_init(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vps_ctx(raw);
    PSNRContext *s = ctx->priv;
    *status = ff_framesync_init_dualinput(&s->fs, ctx);
    return true;
}

bool vps_copy_link(uint64_t raw)
{
    AVFilterContext *ctx = vps_ctx(raw);
    AVFilterLink *out = ctx->outputs[0], *in = ctx->inputs[0];
    out->w = in->w;
    out->h = in->h;
    out->time_base = in->time_base;
    out->sample_aspect_ratio = in->sample_aspect_ratio;
    ff_filter_link(out)->frame_rate = ff_filter_link(in)->frame_rate;
    return true;
}

bool vps_sync_config(uint64_t ctx, uint64_t *status)
{
    *status = ff_framesync_configure(&vps_state(ctx)->fs);
    return true;
}

bool vps_time_base(uint64_t raw, uint64_t *mismatch)
{
    AVFilterContext *ctx = vps_ctx(raw);
    AVFilterLink *out = ctx->outputs[0];
    out->time_base = vps_state(raw)->fs.time_base;
    *mismatch = av_cmp_q(ctx->inputs[0]->time_base, out->time_base) || av_cmp_q(ctx->inputs[1]->time_base, out->time_base);
    return true;
}

bool vps_warn_time(uint64_t raw)
{
    AVFilterContext *ctx = vps_ctx(raw);
    AVRational a = ctx->inputs[0]->time_base, b = ctx->inputs[1]->time_base;
    av_log(ctx, AV_LOG_WARNING, "not matching timebases found between first input: %d/%d and second input %d/%d, results may be incorrect!\n",
           a.num, a.den, b.num, b.den);
    return true;
}

static int config_output(AVFilterLink *out)
{
    uint64_t code;
    return vive_psnr_output_link((uintptr_t)out->src, &code) ? (int)code : AVERROR_BUG;
}

bool vps_get_frames(uint64_t raw, uint64_t *main, uint64_t *ref, uint64_t *disabled,
                    uint64_t *main_range, uint64_t *ref_range, uint64_t *code)
{
    PSNRFrameJob *job = vps_job(raw);
    PSNRContext *s = job->ctx->priv;
    *code = ff_framesync_dualinput_get(&s->fs, &job->main, &job->ref);
    *main = (uintptr_t)job->main;
    *ref = (uintptr_t)job->ref;
    *disabled = job->ctx->is_disabled;
    *main_range = job->main ? job->main->color_range : 0;
    *ref_range = job->ref ? job->ref->color_range : 0;
    return true;
}

bool vps_warn_range(uint64_t raw)
{
    PSNRFrameJob *job = vps_job(raw);
    av_log(job->ctx, AV_LOG_WARNING, "master and reference frames use different color ranges (%s != %s)\n",
           av_color_range_name(job->main->color_range), av_color_range_name(job->ref->color_range));
    return true;
}

typedef struct PSNRPlane {
    const uint8_t *base;
    size_t extent, origin;
    ptrdiff_t stride;
} PSNRPlane;

static PSNRPlane plane_window(const AVFrame *frame, int plane, int first, int rows, size_t row_bytes)
{
    ptrdiff_t stride = frame->linesize[plane];
    const uint8_t *row = frame->data[plane] + first * stride;
    ptrdiff_t last = (rows - 1) * stride;
    size_t origin = last < 0 ? (size_t)-last : 0;
    return (PSNRPlane){ row - origin, (size_t)(last < 0 ? -last : last) + row_bytes, origin, stride };
}

bool vps_distance(uint64_t raw, uint64_t plane, uint64_t start, uint64_t end,
                  uint64_t width, uint64_t bytes, uint64_t *score)
{
    PSNRFrameJob *job = vps_job(raw);
    int count = end - start;
    PSNRPlane a = plane_window(job->main, plane, start, count, width * bytes);
    PSNRPlane b = plane_window(job->ref, plane, start, count, width * bytes);
    return vive_psnr_tile(a.base, a.extent, b.base, b.extent, a.origin, a.stride, b.origin, b.stride,
                          count, width, bytes, HAVE_BIGENDIAN, score);
}

bool vps_store_score(uint64_t raw, uint64_t index, uint64_t plane, uint64_t score)
{
    vps_frame_state(raw)->score[index][plane] = score;
    return true;
}

bool vps_read_score(uint64_t raw, uint64_t index, uint64_t plane, uint64_t *score)
{
    *score = vps_frame_state(raw)->score[index][plane];
    return true;
}

static int measure_slice(AVFilterContext *ctx, void *opaque, int index, int jobs)
{
    PSNRFrameJob *job = opaque;
    const PSNRContext *s = ctx->priv;
    if (vive_psnr_slice((uintptr_t)job, s->measure, sizeof(s->measure), index, jobs)) return 0;
    atomic_store_explicit(&job->failed, true, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vps_execute(uint64_t raw, uint64_t jobs)
{
    PSNRFrameJob *job = vps_job(raw);
    ff_filter_execute(job->ctx, measure_slice, job, NULL, jobs);
    return !atomic_load_explicit(&job->failed, memory_order_relaxed);
}

bool vps_metadata(uint64_t raw, const uint8_t *name, size_t length, uint64_t channel, uint64_t encoded)
{
    char key[128], value[128];
    const char suffix[2] = { (char)channel, 0 };
    snprintf(key, sizeof(key), "%.*s%s", (int)length, (const char *)name, suffix);
    snprintf(value, sizeof(value), "%f", av_int2float((uint32_t)encoded));
    av_dict_set(&vps_job(raw)->main->metadata, key, value, 0);
    return true;
}

bool vps_text(uint64_t raw, const uint8_t *text, size_t length)
{
    fwrite(text, 1, length, vps_frame_state(raw)->stats_file);
    return true;
}

bool vps_character(uint64_t raw, uint64_t character)
{
    fputc((int)character, vps_frame_state(raw)->stats_file);
    return true;
}

bool vps_number(uint64_t raw, uint64_t value)
{
    fprintf(vps_frame_state(raw)->stats_file, "%"PRId64, (int64_t)value);
    return true;
}

bool vps_decimal(uint64_t raw, uint64_t value)
{
    fprintf(vps_frame_state(raw)->stats_file, "%0.2f", av_int2double(value));
    return true;
}

bool vps_summary_part(uint64_t raw, uint64_t channel, uint64_t value)
{
    PSNRFrameJob *job = vps_job(raw);
    av_strlcatf(job->summary, sizeof(job->summary), " %c:%f", (int)channel, av_int2double(value));
    return true;
}

bool vps_summary_log(uint64_t raw, uint64_t mean, uint64_t low, uint64_t high)
{
    PSNRFrameJob *job = vps_job(raw);
    av_log(job->ctx, AV_LOG_INFO, "PSNR%s average:%f min:%f max:%f\n", job->summary,
           av_int2double(mean), av_int2double(low), av_int2double(high));
    return true;
}

bool vps_free_frame(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vps_send(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(vps_job(raw)->ctx->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

static int do_psnr(FFFrameSync *fs)
{
    PSNRContext *s = fs->parent->priv;
    PSNRFrameJob job = { .ctx = fs->parent };
    uint64_t code;
    return vive_psnr_event((uintptr_t)&job, s->measure, sizeof(s->measure), s->nb_threads, s->stats_file != NULL,
                           s->stats_version, s->stats_add_max, &code) ? (int)code : AVERROR_BUG;
}

static int activate(AVFilterContext *ctx)
{
    PSNRContext *s = ctx->priv;
    return ff_framesync_activate(&s->fs);
}

bool vps_sync_clear(uint64_t ctx)
{
    ff_framesync_uninit(&vps_state(ctx)->fs);
    return true;
}

bool vps_free_scores(uint64_t ctx, uint64_t worker)
{
    av_freep(&vps_state(ctx)->score[worker]);
    return true;
}

bool vps_free_table(uint64_t ctx)
{
    av_freep(&vps_state(ctx)->score);
    return true;
}

bool vps_close_file(uint64_t ctx)
{
    fclose(vps_state(ctx)->stats_file);
    return true;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    PSNRContext *s = ctx->priv;
    PSNRFrameJob job = { .ctx = ctx };
    vive_psnr_close((uintptr_t)ctx, (uintptr_t)&job, s->measure, sizeof(s->measure), s->nb_threads,
                    s->score != NULL, s->stats_file && s->stats_file != stdout);
}
