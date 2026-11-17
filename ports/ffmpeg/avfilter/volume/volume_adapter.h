/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <volume_vive.h>
#include "libavutil/intfloat.h"
#include "control_adapter.h"

static AVFilterLink *vvol_link(uint64_t link)
{
    return (AVFilterLink *)(uintptr_t)link;
}

static AVFrame *vvol_frame(uint64_t frame)
{
    return (AVFrame *)(uintptr_t)frame;
}

bool vvol_geometry(uint64_t link, uint64_t input, uint64_t *gain_bits, uint64_t *gain_q8,
                   uint64_t *precision, uint64_t *writable, uint64_t *planes)
{
    VolumeContext *vol = vvol_link(link)->dst->priv;
    *gain_bits = av_double2int(vol->volume);
    *gain_q8 = (uint32_t)vol->volume_i;
    *precision = vol->precision;
    *writable = av_frame_is_writable(vvol_frame(input));
    *planes = vol->planes;
    return true;
}

bool vvol_new_output(uint64_t link, uint64_t input, uint64_t *raw, uint64_t *why)
{
    AVFrame *in = vvol_frame(input);
    AVFrame *out = ff_get_audio_buffer(vvol_link(link)->dst->outputs[0], in->nb_samples);
    if (!out) {
        *why = AVERROR(ENOMEM);
        return false;
    }
    int ret = av_frame_copy_props(out, in);
    if (ret < 0) {
        av_frame_free(&out);
        *why = ret;
        return false;
    }
    *raw = (uintptr_t)out;
    return true;
}

bool vvol_scale(uint64_t link, uint64_t input, uint64_t output, uint64_t plane)
{
    AVFrame *in = vvol_frame(input), *out = vvol_frame(output);
    VolumeContext *vol = vvol_link(link)->dst->priv;
    static const uint8_t formats[] = {
        [AV_SAMPLE_FMT_U8] = 0, [AV_SAMPLE_FMT_S16] = 1, [AV_SAMPLE_FMT_S32] = 2,
        [AV_SAMPLE_FMT_FLT] = 3, [AV_SAMPLE_FMT_DBL] = 4,
    };
    size_t samples = (size_t)in->nb_samples * (av_sample_fmt_is_planar(in->format) ? 1 : vol->channels);
    size_t bytes = samples * av_get_bytes_per_sample(in->format);
    uint64_t written;
    return vive_volume_plane(input == output ? NULL : in->extended_data[plane],
                             input == output ? 0 : bytes, out->extended_data[plane], bytes,
                             formats[av_get_packed_sample_fmt(in->format)], HAVE_BIGENDIAN,
                             (uint32_t)vol->volume_i, av_double2int(vol->volume),
                             vol->s32_rounding, &written)
           && written == bytes;
}

bool vvol_dispose(uint64_t raw)
{
    AVFrame *frame = vvol_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vvol_clock(uint64_t link, uint64_t raw, uint64_t *consumed, uint64_t *samples)
{
    VolumeContext *vol = vvol_link(link)->dst->priv;
    *consumed = av_double2int(vol->var_values[VAR_NB_CONSUMED_SAMPLES]);
    *samples = vvol_frame(raw)->nb_samples;
    return true;
}

bool vvol_send(uint64_t link, uint64_t raw, uint64_t total, uint64_t *status)
{
    AVFilterContext *ctx = vvol_link(link)->dst;
    VolumeContext *vol = ctx->priv;
    vol->var_values[VAR_NB_CONSUMED_SAMPLES] = av_int2double(total);
    *status = ff_filter_frame(ctx->outputs[0], vvol_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    uint64_t status;
    return vive_volume_frame((uintptr_t)inlink, (uintptr_t)in, &status)
         ? (int)(int64_t)status : AVERROR_EXTERNAL;
}
