/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "surround_setup_abi.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vsu_ctx(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

static AudioSurroundContext *vsu_state(uint64_t raw)
{
    return vsu_ctx(raw)->priv;
}

static uint64_t vsu_mask(const AVChannelLayout *layout)
{
    return layout->order == AV_CHANNEL_ORDER_NATIVE ? layout->u.mask : 0;
}

bool vsu_cutoff_error(uint64_t raw)
{
    AudioSurroundContext *s = vsu_state(raw);
    av_log(vsu_ctx(raw), AV_LOG_ERROR, "Low cut-off '%d' should be less than high cut-off '%d'.\n",
           s->lowcutf, s->highcutf);
    return true;
}

bool vsu_layout_error(uint64_t raw)
{
    AudioSurroundContext *s = vsu_state(raw);
    char in_name[128], out_name[128];
    av_channel_layout_describe(&s->out_ch_layout, out_name, sizeof(out_name));
    av_channel_layout_describe(&s->in_ch_layout, in_name, sizeof(in_name));
    av_log(vsu_ctx(raw), AV_LOG_ERROR, "Unsupported upmix: '%s' -> '%s'.\n", in_name, out_name);
    return true;
}

bool vsu_select_mode(uint64_t raw, uint64_t mode)
{
    AudioSurroundContext *s = vsu_state(raw);
    s->mode = mode;
    s->create_lfe = av_channel_layout_index_from_channel(&s->out_ch_layout, AV_CHAN_LOW_FREQUENCY) >= 0;
    return true;
}

bool vsu_window_new(uint64_t raw, uint64_t size)
{
    AudioSurroundContext *s = vsu_state(raw);
    s->window_func_lut = av_calloc(size, sizeof(*s->window_func_lut));
    return !!s->window_func_lut;
}

bool vsu_window_generate(uint64_t raw, uint64_t *recommended)
{
    AudioSurroundContext *s = vsu_state(raw);
    float overlap;
    generate_window_func(s->window_func_lut, s->win_size, s->win_func, &overlap);
    *recommended = av_float2int(overlap);
    return true;
}

bool vsu_scratch_new(uint64_t count, uint64_t *handle)
{
    *handle = (uintptr_t)av_calloc(count, sizeof(float));
    return !!*handle;
}

bool vsu_window_finish(uint64_t raw, uint64_t handle, uint64_t recommended)
{
    AudioSurroundContext *s = vsu_state(raw);
    size_t bytes = (size_t)s->win_size * sizeof(float);
    uint64_t chosen, hop, gain;
    if (!vive_surround_window((uint8_t *)s->window_func_lut, bytes, (uint8_t *)(uintptr_t)handle, bytes,
                              av_float2int(s->overlap), recommended, HAVE_BIGENDIAN, &chosen, &hop, &gain))
        return false;
    s->overlap = av_int2float(chosen);
    s->hop_size = hop;
    s->win_gain = av_int2float(gain);
    return true;
}

bool vsu_scratch_free(uint64_t raw)
{
    av_free((void *)(uintptr_t)raw);
    return true;
}

bool vsu_update_hop(uint64_t raw)
{
    AudioSurroundContext *s = vsu_state(raw);
    uint64_t hop;
    if (!vive_surround_hop(s->win_size, av_float2int(s->overlap), &hop))
        return false;
    s->hop_size = hop;
    return true;
}

bool vsu_apply_spread(uint64_t raw)
{
    AudioSurroundContext *s = vsu_state(raw);
    if (!vive_surround_setup_spread((uint8_t *)s->f_x, sizeof(s->f_x), (uint8_t *)s->f_y, sizeof(s->f_y),
                                    av_float2int(s->all_x), av_float2int(s->all_y), HAVE_BIGENDIAN))
        return false;
    s->all_x = s->all_y = -1.f;
    return true;
}

bool vsu_transform_bank(uint64_t raw, uint64_t output, uint64_t count)
{
    AudioSurroundContext *s = vsu_state(raw);
    AVTXContext ***bank = output ? &s->irdft : &s->rdft;
    int *channels = output ? &s->nb_out_channels : &s->nb_in_channels;
    *bank = av_calloc(count, sizeof(**bank));
    if (!*bank)
        return false;
    *channels = count;
    return true;
}

bool vsu_transform_init(uint64_t raw, uint64_t output, uint64_t index, uint64_t size, uint64_t *code)
{
    AudioSurroundContext *s = vsu_state(raw);
    AVTXContext **bank = output ? s->irdft : s->rdft;
    float scale = 1.f;
    *code = av_tx_init(&bank[index], output ? &s->itx_fn : &s->tx_fn, AV_TX_FLOAT_RDFT,
                       (int)output, size, &scale, 0);
    return true;
}

bool vsu_level_bank(uint64_t raw, uint64_t output, uint64_t count)
{
    AudioSurroundContext *s = vsu_state(raw);
    float **levels = output ? &s->output_levels : &s->input_levels;
    *levels = av_malloc_array(count, sizeof(**levels));
    return !!*levels;
}

bool vsu_apply_levels(uint64_t raw, uint64_t output)
{
    AudioSurroundContext *s = vsu_state(raw);
    float *global = output ? &s->level_out : &s->level_in;
    float *levels = output ? s->output_levels : s->input_levels;
    const float *gains = output ? s->f_o : s->f_i;
    size_t count = output ? s->nb_out_channels : s->nb_in_channels;
    uint64_t mask = vsu_mask(output ? &s->out_ch_layout : &s->in_ch_layout);
    if (!vive_surround_setup_levels((uint8_t *)levels, count * sizeof(float),
                                    (const uint8_t *)gains, SC_NB * sizeof(float),
                                    mask, av_float2int(*global), HAVE_BIGENDIAN))
        return false;
    *global = -1.f;
    return true;
}

static AVFrame **vsu_plane_slot(AudioSurroundContext *s, uint64_t slot)
{
    AVFrame **slots[] = { &s->window, &s->input_in, &s->input, &s->sfactors,
                          &s->output_out, &s->output, &s->overlap_buffer };
    return slots[slot];
}

bool vsu_plane_new(uint64_t raw, uint64_t slot, uint64_t samples, uint64_t *yes)
{
    AVFilterContext *ctx = vsu_ctx(raw);
    AVFrame **frame = vsu_plane_slot(ctx->priv, slot);
    *frame = ff_get_audio_buffer(slot < 3 ? ctx->inputs[0] : ctx->outputs[0], samples);
    *yes = !!*frame;
    return true;
}

bool vsu_cutoffs(uint64_t raw, uint64_t rate)
{
    AudioSurroundContext *s = vsu_state(raw);
    uint64_t low, high;
    if (!vive_surround_cutoff(rate, s->win_size, s->lowcutf, &low) ||
        !vive_surround_cutoff(rate, s->win_size, s->highcutf, &high))
        return false;
    s->lowcut = av_int2float(low);
    s->highcut = av_int2float(high);
    return true;
}

bool vsu_scene_new(uint64_t raw, uint64_t bins)
{
    AudioSurroundContext *s = vsu_state(raw);
    s->rdft_size = bins;
    s->scene = av_calloc(bins, 64);
    return !!s->scene;
}

bool vsu_plane_free(uint64_t raw, uint64_t slot)
{
    av_frame_free(vsu_plane_slot(vsu_state(raw), slot));
    return true;
}

bool vsu_transform_free(uint64_t raw, uint64_t output, uint64_t index)
{
    AudioSurroundContext *s = vsu_state(raw);
    av_tx_uninit(&(output ? s->irdft : s->rdft)[index]);
    return true;
}

bool vsu_storage_free(uint64_t raw, uint64_t slot)
{
    AudioSurroundContext *s = vsu_state(raw);
    void *slots[] = { &s->input_levels, &s->output_levels, &s->rdft, &s->irdft,
                      &s->window_func_lut, &s->scene };
    av_freep(slots[slot]);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    AudioSurroundContext *s = ctx->priv;
    uint64_t status;
    if (!vive_surround_setup_init((uintptr_t)ctx, vsu_mask(&s->in_ch_layout), vsu_mask(&s->out_ch_layout),
                                  s->lowcutf, s->highcutf, s->win_size, AVERROR(EINVAL), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int vsu_configure(AVFilterContext *ctx, AVFilterLink *link, int output)
{
    AudioSurroundContext *s = ctx->priv;
    uint64_t status;
    if (!vive_surround_setup_link((uintptr_t)ctx, output, link->ch_layout.nb_channels, s->win_size,
                                  link->sample_rate, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static int config_input(AVFilterLink *link)
{
    return vsu_configure(link->dst, link, 0);
}

static int config_output(AVFilterLink *link)
{
    return vsu_configure(link->src, link, 1);
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int res_len, int flags)
{
    uint64_t status;
    int ret = ff_filter_process_command(ctx, cmd, args, res, res_len, flags);
    if (!vive_surround_setup_command((uintptr_t)ctx, ret, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioSurroundContext *s = ctx->priv;
    vive_surround_setup_uninit((uintptr_t)ctx, s->nb_in_channels, s->nb_out_channels);
}
