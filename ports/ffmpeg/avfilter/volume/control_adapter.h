/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg af_volume, Stefano Sabatini (2011) and Justin Ruggles (2012). */
#ifndef VIVE_AVFILTER_VOLUME_CONTROL_ADAPTER_H
#define VIVE_AVFILTER_VOLUME_CONTROL_ADAPTER_H
#include "control.h"
#if ARCH_X86 && HAVE_X86ASM
#include "libavutil/x86/cpu.h"
#endif
#include "libavutil/intfloat.h"

static AVFilterContext *vvc_context(uint64_t ctx)
{
    return (AVFilterContext *)(uintptr_t)ctx;
}

static VolumeContext *vvc_volume(uint64_t ctx)
{
    return vvc_context(ctx)->priv;
}

bool vvc_parse(uint64_t ctx, uint64_t text, uint64_t *expr, uint64_t *status)
{
    const char *source = (const char *)(uintptr_t)text;
    AVExpr *parsed = NULL;
    int ret = av_expr_parse(&parsed, source, var_names, NULL, NULL, NULL, NULL, 0, vvc_context(ctx));
    if (ret < 0)
        av_log(vvc_context(ctx), AV_LOG_ERROR, "Error when evaluating the volume expression '%s'\n", source);
    *expr = (uintptr_t)parsed;
    *status = ret;
    return true;
}

bool vvc_install(uint64_t ctx, uint64_t expr)
{
    VolumeContext *vol = vvc_volume(ctx);
    av_expr_free(vol->volume_pexpr);
    vol->volume_pexpr = (AVExpr *)(uintptr_t)expr;
    return true;
}

bool vvc_evaluate(uint64_t ctx, uint64_t *bits)
{
    VolumeContext *vol = vvc_volume(ctx);
    vol->volume = av_expr_eval(vol->volume_pexpr, vol->var_values, NULL);
    *bits = av_double2int(vol->volume);
    return true;
}

bool vvc_invalid_gain(uint64_t ctx, uint64_t per_frame)
{
    if (per_frame)
        av_log(vvc_context(ctx), AV_LOG_WARNING, "Invalid value NaN for volume, setting to 0\n");
    else
        av_log(vvc_context(ctx), AV_LOG_ERROR, "Invalid value NaN for volume\n");
    return true;
}

bool vvc_evaluated(uint64_t ctx, uint64_t requested, uint64_t applied, uint64_t fixed, uint64_t q)
{
    VolumeContext *vol = vvc_volume(ctx);
    vol->var_values[VAR_VOLUME] = av_int2double(requested);
    vol->volume = av_int2double(applied);
    av_log(vvc_context(ctx), AV_LOG_VERBOSE, "n:%f t:%f pts:%f precision:%s ",
           vol->var_values[VAR_N], vol->var_values[VAR_T], vol->var_values[VAR_PTS],
           precision_str[vol->precision]);
    if (fixed) {
        vol->volume_i = (int32_t)q;
        av_log(vvc_context(ctx), AV_LOG_VERBOSE, "volume_i:%d/255 ", vol->volume_i);
    }
    return true;
}

bool vvc_report_gain(uint64_t ctx, uint64_t db)
{
    av_log(vvc_context(ctx), AV_LOG_VERBOSE, "volume:%f volume_dB:%f\n",
           vvc_volume(ctx)->volume, av_int2double(db));
    return true;
}

bool vvc_use_kernel(uint64_t ctx, uint64_t policy)
{
    vvc_volume(ctx)->s32_rounding = policy;
    return true;
}

bool vvc_fixed_kernels(uint64_t raw, uint64_t *sse2, uint64_t *atom, uint64_t *avx)
{
    *sse2 = *atom = *avx = 0;
#if ARCH_X86 && HAVE_X86ASM
    VolumeContext *vol = vvc_volume(raw);
    if (av_get_packed_sample_fmt(vol->sample_fmt) == AV_SAMPLE_FMT_S32) {
        int flags = av_get_cpu_flags();
        *sse2 = EXTERNAL_SSE2(flags);
        *atom = EXTERNAL_SSSE3(flags) && (flags & AV_CPU_FLAG_ATOM);
        *avx = EXTERNAL_AVX_FAST(flags);
    }
#endif
    return true;
}

bool vvc_set_variable(uint64_t ctx, uint64_t key, uint64_t bits)
{
    vvc_volume(ctx)->var_values[key] = av_int2double(bits);
    return true;
}

bool vvc_configured(uint64_t ctx)
{
    VolumeContext *vol = vvc_volume(ctx);
    av_log(vvc_context(ctx)->inputs[0]->src, AV_LOG_VERBOSE, "tb:%f sample_rate:%f nb_channels:%f\n",
           vol->var_values[VAR_TB], vol->var_values[VAR_SAMPLE_RATE], vol->var_values[VAR_NB_CHANNELS]);
    return true;
}

bool vvc_replay_fields(uint64_t frame, uint64_t *track, uint64_t *track_peak,
                       uint64_t *album, uint64_t *album_peak)
{
    AVFrameSideData *sd = av_frame_get_side_data((AVFrame *)(uintptr_t)frame, AV_FRAME_DATA_REPLAYGAIN);
    if (!sd)
        return false;
    const AVReplayGain *info = (const AVReplayGain *)sd->data;
    *track = (uint32_t)info->track_gain;
    *album = (uint32_t)info->album_gain;
    *track_peak = info->track_peak;
    *album_peak = info->album_peak;
    return true;
}

bool vvc_remove_replay(uint64_t frame)
{
    av_frame_remove_side_data((AVFrame *)(uintptr_t)frame, AV_FRAME_DATA_REPLAYGAIN);
    return true;
}

bool vvc_replayed(uint64_t ctx, uint64_t gain, uint64_t applied, uint64_t q, uint64_t missing)
{
    VolumeContext *vol = vvc_volume(ctx);
    if (missing)
        av_log(vvc_context(ctx), AV_LOG_WARNING, "Both ReplayGain gain values are unknown.\n");
    av_log(vvc_context(ctx), AV_LOG_VERBOSE, "Using gain %f dB from replaygain side data.\n",
           av_int2double(gain));
    vol->volume = av_int2double(applied);
    vol->volume_i = (int32_t)q;
    return true;
}

bool vvc_set_clock(uint64_t ctx, uint64_t pts, uint64_t seconds, uint64_t count, uint64_t first)
{
    double *vars = vvc_volume(ctx)->var_values;
    vars[VAR_PTS] = av_int2double(pts);
    vars[VAR_T] = av_int2double(seconds);
    vars[VAR_N] = av_int2double(count);
    if (first) {
        vars[VAR_STARTPTS] = vars[VAR_PTS];
        vars[VAR_STARTT] = vars[VAR_T];
    }
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    VolumeContext *vol = ctx->priv;
    uint64_t status;
    return vive_volume_init_expr((uintptr_t)ctx, (uintptr_t)vol->volume_expr, &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    VolumeContext *vol = ctx->priv;
    av_expr_free(vol->volume_pexpr);
}

static int query_formats(const AVFilterContext *ctx, AVFilterFormatsConfig **cfg_in,
                         AVFilterFormatsConfig **cfg_out)
{
    static const enum AVSampleFormat packed[] = {
        AV_SAMPLE_FMT_U8, AV_SAMPLE_FMT_S16, AV_SAMPLE_FMT_S32, AV_SAMPLE_FMT_FLT, AV_SAMPLE_FMT_DBL
    };
    const VolumeContext *vol = ctx->priv;
    enum AVSampleFormat accepted[2 * FF_ARRAY_ELEMS(packed) + 1];
    uint64_t mask;
    int n = 0;
    if (!vive_volume_formats(vol->precision, &mask))
        return AVERROR_BUG;
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(packed); i++) {
        if (mask & (1U << i)) {
            accepted[n++] = packed[i];
            accepted[n++] = av_get_planar_sample_fmt(packed[i]);
        }
    }
    accepted[n] = AV_SAMPLE_FMT_NONE;
    return ff_set_sample_formats_from_list2(ctx, cfg_in, cfg_out, accepted);
}

static int config_output(AVFilterLink *outlink)
{
    AVFilterContext *ctx = outlink->src;
    AVFilterLink *link = ctx->inputs[0];
    VolumeContext *vol = ctx->priv;
    uint64_t status;
    vol->sample_fmt = link->format;
    vol->channels = link->ch_layout.nb_channels;
    vol->planes = av_sample_fmt_is_planar(link->format) ? vol->channels : 1;
    return vive_volume_configure((uintptr_t)ctx, vol->eval_mode == EVAL_MODE_FRAME,
                                 vol->precision == PRECISION_FIXED, vol->channels, link->sample_rate,
                                 av_double2int(av_q2d(link->time_base)), AVERROR(EINVAL), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    VolumeContext *vol = ctx->priv;
    uint64_t status;
    return vive_volume_command((uintptr_t)ctx, (uintptr_t)args, !strcmp(cmd, "volume"),
                               vol->eval_mode == EVAL_MODE_FRAME, vol->precision == PRECISION_FIXED,
                               AVERROR(EINVAL), AVERROR(ENOSYS), &status)
        ? (int)(int64_t)status : AVERROR_BUG;
}

bool vvol_frame_controls(uint64_t raw_link, uint64_t raw_frame)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw_link;
    AVFrame *frame = (AVFrame *)(uintptr_t)raw_frame;
    VolumeContext *vol = link->dst->priv;
    return vive_volume_control_frame((uintptr_t)link->dst, raw_frame, vol->replaygain,
                                     av_double2int(vol->replaygain_preamp), vol->replaygain_noclip,
                                     av_double2int(vol->var_values[VAR_STARTPTS]), av_double2int(TS2D(frame->pts)),
                                     av_double2int(TS2T(frame->pts, link->time_base)),
                                     av_double2int(ff_filter_link(link)->frame_count_out),
                                     vol->eval_mode == EVAL_MODE_FRAME, vol->precision == PRECISION_FIXED,
                                     AVERROR(EINVAL));
}
#endif
