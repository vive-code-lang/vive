/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ebur128.h"
#include "libavutil/intfloat.h"
#include "libavutil/intreadwrite.h"
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL
#include "libavutil/x86/cpu.h"
#endif

enum { EBU_MEASURE_BYTES = 128112, EBU_HISTOGRAM_BYTES = 32004 };
static AVFilterContext *veu_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static EBUR128Context *veu_state(uint64_t raw) { return veu_ctx(raw)->priv; }
static AVFrame *veu_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }
static uint8_t *veu_bytes(double *p) { return (uint8_t *)p; }

bool veu_create_histograms(uint64_t raw)
{
    EBUR128Context *s = veu_state(raw);
    s->meter_state = av_malloc(EBU_MEASURE_BYTES);
    s->hist400 = av_malloc(EBU_HISTOGRAM_BYTES);
    s->hist3000 = av_malloc(EBU_HISTOGRAM_BYTES);
    if (!s->meter_state || !s->hist400 || !s->hist3000 ||
        !vive_ebu_histograms(s->meter_state, EBU_MEASURE_BYTES, s->hist400, EBU_HISTOGRAM_BYTES,
                             s->hist3000, EBU_HISTOGRAM_BYTES))
        return false;
    s->integrated_loudness = av_int2double(AV_RL64(s->meter_state + 48));
    return true;
}
bool veu_coefficients(uint64_t raw, uint64_t rate)
{
    EBUR128Context *s = veu_state(raw);
    return vive_ebu_coefficients(s->coeff, sizeof(s->coeff), rate);
}
bool veu_select_block(uint64_t raw, uint64_t block) { veu_state(raw)->nb_samples = block; return true; }
bool veu_allocate_planes(uint64_t raw, uint64_t channels, uint64_t short_bins, uint64_t long_bins)
{
    EBUR128Context *s = veu_state(raw);
    s->nb_channels = channels;
    s->n400 = short_bins;
    s->n3000 = long_bins;
    s->filter_state = av_calloc(channels, 48);
    s->ch_weighting = av_calloc(channels,sizeof(double));
    s->sum400 = av_calloc(channels,sizeof(double));
    s->sum3000 = av_calloc(channels,sizeof(double));
    s->cache400 = av_calloc(short_bins,channels * sizeof(double));
    s->cache3000 = av_calloc(long_bins,channels * sizeof(double));
#if ARCH_X86_64 && HAVE_AVX_EXTERNAL
    s->avx = EXTERNAL_AVX(av_get_cpu_flags()) && channels >= 2;
#endif
    return s->filter_state && s->ch_weighting && s->sum400 && s->sum3000 && s->cache400 && s->cache3000;
}
bool veu_channel_id(uint64_t raw, uint64_t ch, uint64_t *id)
{
    AVFilterContext *ctx = veu_ctx(raw);
    *id = av_channel_layout_channel_from_index(&ctx->outputs[veu_state(raw)->do_video]->ch_layout,ch);
    return true;
}
bool veu_set_weight(uint64_t raw, uint64_t ch, uint64_t value)
{
    veu_state(raw)->ch_weighting[ch] = av_int2double(value);
    return true;
}
bool veu_true_peak_storage(uint64_t raw, uint64_t ch, uint64_t length)
{
#if CONFIG_SWRESAMPLE
    EBUR128Context *s = veu_state(raw);
    s->swr_buf = av_malloc_array(length, ch * sizeof(double));
    s->true_peaks = av_calloc(ch, sizeof(double));
    s->true_peaks_per_frame = av_calloc(ch, sizeof(double));
    s->swr_ctx = swr_alloc();
    return s->swr_buf && s->true_peaks && s->true_peaks_per_frame && s->swr_ctx;
#else
    return false;
#endif
}
bool veu_configure_resampler(uint64_t raw, uint64_t rate, uint64_t *status)
{
#if CONFIG_SWRESAMPLE
    EBUR128Context *s = veu_state(raw);
    AVFilterLink *out = veu_ctx(raw)->outputs[s->do_video];
    av_opt_set_chlayout(s->swr_ctx, "in_chlayout", &out->ch_layout, 0);
    av_opt_set_int(s->swr_ctx, "in_sample_rate", out->sample_rate, 0);
    av_opt_set_sample_fmt(s->swr_ctx, "in_sample_fmt", out->format, 0);
    av_opt_set_chlayout(s->swr_ctx, "out_chlayout", &out->ch_layout, 0);
    av_opt_set_int(s->swr_ctx, "out_sample_rate", rate, 0);
    av_opt_set_sample_fmt(s->swr_ctx, "out_sample_fmt", out->format, 0);
    *status = swr_init(s->swr_ctx);
    return true;
#else
    return false;
#endif
}
bool veu_sample_peak_storage(uint64_t raw, uint64_t channels)
{
    return (veu_state(raw)->sample_peaks = av_calloc(channels, sizeof(double))) != NULL;
}
bool veu_resample(uint64_t raw, uint64_t frame, uint64_t *samples)
{
#if CONFIG_SWRESAMPLE
    EBUR128Context *s = veu_state(raw);
    AVFrame *in = veu_frame(frame);
    *samples = swr_convert(s->swr_ctx, (uint8_t **)&s->swr_buf, 19200,
                           (const uint8_t **)in->data, in->nb_samples);
    return true;
#else
    return false;
#endif
}
bool veu_true_peaks(uint64_t raw, uint64_t n)
{
#if CONFIG_SWRESAMPLE
    EBUR128Context *s = veu_state(raw);
    size_t span = s->nb_channels * sizeof(double);
    uint64_t max, db;
    if (!vive_ebu_peak(veu_bytes(s->swr_buf), n * span, veu_bytes(s->true_peaks_per_frame), span,
                       s->nb_channels, HAVE_BIGENDIAN, 1, &max) ||
        !vive_ebu_merge_peaks(veu_bytes(s->true_peaks_per_frame), span, veu_bytes(s->true_peaks), span,
                              max, HAVE_BIGENDIAN, &db))
        return false;
    s->true_peak = av_int2double(db);
    return true;
#else
    return false;
#endif
}
bool veu_sample_peaks(uint64_t raw, uint64_t frame, uint64_t samples)
{
    EBUR128Context *s = veu_state(raw);
    size_t span = s->nb_channels * sizeof(double);
    uint64_t max, db;
    if (!vive_ebu_peak(veu_frame(frame)->data[0], samples * span, veu_bytes(s->sample_peaks), span,
                       s->nb_channels, HAVE_BIGENDIAN, 0, &max) || !vive_ebu_db(max, &db))
        return false;
    s->sample_peak = av_int2double(db);
    return true;
}
bool veu_samples(uint64_t raw, uint64_t frame, uint64_t start, uint64_t n)
{
    EBUR128Context *s = veu_state(raw);
    size_t span = s->nb_channels * sizeof(double);
    return vive_ebu_pass(veu_frame(frame)->data[0] + start * span, n * span, s->coeff, sizeof(s->coeff),
        s->filter_state, s->nb_channels * 48, veu_bytes(s->cache400), s->n400 * span,
        veu_bytes(s->cache3000), s->n3000 * span, veu_bytes(s->sum400), span,
        veu_bytes(s->sum3000), span, s->cursors, sizeof(s->cursors),s->nb_channels,s->avx,HAVE_BIGENDIAN);
}
bool veu_tick(uint64_t raw)
{
    EBUR128Context *s = veu_state(raw);
    size_t span = s->nb_channels * sizeof(double);
    if (!vive_ebu_tick(s->meter_state,EBU_MEASURE_BYTES,s->hist400,EBU_HISTOGRAM_BYTES,s->hist3000,
                       EBU_HISTOGRAM_BYTES,veu_bytes(s->ch_weighting),span,veu_bytes(s->sum400),span,
                       veu_bytes(s->sum3000),span,s->n400,s->n3000,AV_RL64(s->cursors+16),
                       AV_RL64(s->cursors+24),s->nb_channels==1 && s->dual_mono,av_double2int(s->pan_law),
                       HAVE_BIGENDIAN))
        return false;
    s->integrated_loudness = av_int2double(AV_RL64(s->meter_state+48));
    s->loudness_range = av_int2double(AV_RL64(s->meter_state+56));
    s->lra_low = av_int2double(AV_RL64(s->meter_state+64));
    s->lra_high = av_int2double(AV_RL64(s->meter_state+72));
    return true;
}
