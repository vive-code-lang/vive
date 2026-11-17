/*
 * SPDX-License-Identifier: LGPL-2.1-or-later
 * Vorbis I decoder, adapted from FFmpeg by Denes Balatoni.
 */
#include "vorbis_dec_packet_abi.h"

typedef struct VorbisFrameJob {
    AVCodecContext *av;
    AVFrame *frame;
    int *got;
    float **planes;
} VorbisFrameJob;

#define VDP_PTR(type, value) ((type *)(uintptr_t)(value))
#define VDP_WORD(ptr) ((uint64_t)(uintptr_t)(ptr))

bool vdp_bits(uint64_t ctx, uint64_t width, uint64_t *value)
{
    *value = get_bits(&VDP_PTR(vorbis_context, ctx)->gb, width);
    return true;
}

bool vdp_select_mode(uint64_t ctx, uint64_t mode, uint64_t *mapping,
                     uint64_t *blockflag, uint64_t *steps, uint64_t *submaps)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    const vorbis_mode *entry = &vc->modes[mode];
    const vorbis_mapping *map = &vc->mappings[entry->mapping];
    vc->mode_number = mode;
    *mapping = VDP_WORD(map);
    *blockflag = entry->blockflag;
    *steps = map->coupling_steps;
    *submaps = map->submaps;
    return true;
}

bool vdp_zero(uint64_t buffer, uint64_t samples)
{
    memset(VDP_PTR(float, buffer), 0, samples * sizeof(float));
    return true;
}

bool vdp_plane(uint64_t planes, uint64_t channel, uint64_t *buffer)
{
    *buffer = VDP_WORD(VDP_PTR(float *, planes)[channel]);
    return true;
}

bool vdp_mux(uint64_t mapping, uint64_t channel, uint64_t *submap)
{
    *submap = VDP_PTR(vorbis_mapping, mapping)->mux[channel];
    return true;
}

bool vdp_floor_read(uint64_t ctx, uint64_t mapping, uint64_t submap,
                    uint64_t output, uint64_t *result)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    const vorbis_mapping *map = VDP_PTR(vorbis_mapping, mapping);
    vorbis_floor *floor = &vc->floors[map->submap_floor[submap]];
    *result = floor->decode(vc, &floor->data, VDP_PTR(float, output));
    return true;
}

bool vdp_pair(uint64_t mapping, uint64_t step, uint64_t *magnitude, uint64_t *angle)
{
    const vorbis_mapping *map = VDP_PTR(vorbis_mapping, mapping);
    *magnitude = map->magnitude[step];
    *angle = map->angle[step];
    return true;
}

bool vdp_residue_read(uint64_t ctx, uint64_t mapping, uint64_t submap, uint64_t channels,
                      uint8_t *skip, size_t skip_size, uint64_t first, uint64_t width,
                      uint64_t left, uint64_t *result)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    const vorbis_mapping *map = VDP_PTR(vorbis_mapping, mapping);
    *result = vorbis_residue_decode(vc, &vc->residues[map->submap_residue[submap]],
                                    channels, skip, vc->channel_residues + first * width,
                                    width, left);
    return true;
}

bool vdp_inverse(uint64_t ctx, uint64_t mag, uint64_t angle, uint64_t width)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    vc->dsp.vorbis_inverse_coupling(vc->channel_residues + mag * width,
                                    vc->channel_residues + angle * width, width);
    return true;
}

bool vdp_buffers(uint64_t ctx, uint64_t channel, uint64_t slot, uint64_t width,
                 uint64_t *data, uint64_t *saved)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    *data = VDP_WORD(vc->channel_residues + slot * width);
    *saved = VDP_WORD(vc->saved + channel * (vc->blocksize[1] / 4));
    return true;
}

bool vdp_multiply(uint64_t ctx, uint64_t output, uint64_t data, uint64_t width)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    float *dst = VDP_PTR(float, output);
    vc->fdsp->vector_fmul(dst, dst, VDP_PTR(float, data), width);
    return true;
}

bool vdp_transform(uint64_t ctx, uint64_t blockflag, uint64_t data, uint64_t input)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    vc->mdct_fn[blockflag](vc->mdct[blockflag], VDP_PTR(float, data),
                          VDP_PTR(float, input), sizeof(float));
    return true;
}

bool vdp_window(uint64_t ctx, uint64_t output, uint64_t output_at, uint64_t saved,
                uint64_t saved_at, uint64_t data, uint64_t win, uint64_t width)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    vc->fdsp->vector_fmul_window(VDP_PTR(float, output) + output_at,
                                 VDP_PTR(float, saved) + saved_at, VDP_PTR(float, data),
                                 vc->win[win], width);
    return true;
}

bool vdp_copy(uint64_t output, uint64_t output_at, uint64_t input,
              uint64_t input_at, uint64_t width)
{
    memcpy(VDP_PTR(float, output) + output_at, VDP_PTR(float, input) + input_at,
           width * sizeof(float));
    return true;
}

bool vdp_remember(uint64_t ctx, uint64_t blockflag)
{
    VDP_PTR(vorbis_context, ctx)->previous_window = blockflag;
    return true;
}

bool vdp_report(uint64_t ctx, uint64_t issue, uint64_t actual, uint64_t limit)
{
    AVCodecContext *av = VDP_PTR(vorbis_context, ctx)->avctx;
    static const char *const messages[] = {
        "Not a Vorbis I audio packet.\n", NULL,
        "Invalid codebook in vorbis_floor_decode.\n",
        "Too many channels in vorbis_floor_decode.\n", "Id header corrupt.\n",
        "Ignoring comment header\n", "Setup header corrupt.\n",
        "Data packet before valid headers\n",
    };
    if (issue == 1)
        av_log(av, AV_LOG_ERROR, "Index value %d out of range (0 - %d) for mode_number\n",
               (int)actual, (int)limit - 1);
    else
        av_log(av, issue == 5 ? AV_LOG_DEBUG : AV_LOG_ERROR, "%s", messages[issue]);
    return true;
}

static int vorbis_parse_audio_packet(vorbis_context *vc, float **floor_ptr)
{
    uint8_t silent[255], skip[255], slots[255];
    uint64_t samples;
    return vive_vdp_audio(VDP_WORD(vc), VDP_WORD(floor_ptr), VDP_WORD(vc->channel_residues),
                          vc->mode_count, (int64_t)vc->previous_window, vc->blocksize[0],
                          vc->blocksize[1], vc->audio_channels, AVERROR_INVALIDDATA,
                          silent, sizeof(silent), skip, sizeof(skip), slots, sizeof(slots),
                          &samples) ? (int)samples : AVERROR_INVALIDDATA;
}

bool vdp_bitstream(uint64_t ctx, const uint8_t *packet, size_t size, uint64_t skip, uint64_t *status)
{
    *status = init_get_bits8(&VDP_PTR(vorbis_context, ctx)->gb, packet + skip, size - skip);
    return true;
}

bool vdp_free(uint64_t ctx)
{
    vorbis_free(VDP_PTR(vorbis_context, ctx));
    return true;
}

bool vdp_ident(uint64_t ctx, uint64_t *status)
{
    *status = vorbis_parse_id_hdr(VDP_PTR(vorbis_context, ctx));
    return true;
}

bool vdp_format(uint64_t ctx, uint64_t *channels, uint64_t *rate)
{
    const vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    *channels = vc->audio_channels;
    *rate = vc->audio_samplerate;
    return true;
}

bool vdp_uninit_layout(uint64_t ctx)
{
    av_channel_layout_uninit(&VDP_PTR(vorbis_context, ctx)->avctx->ch_layout);
    return true;
}

bool vdp_unknown_layout(uint64_t ctx, uint64_t channels)
{
    AVChannelLayout *layout = &VDP_PTR(vorbis_context, ctx)->avctx->ch_layout;
    layout->order = AV_CHANNEL_ORDER_UNSPEC;
    layout->nb_channels = channels;
    return true;
}

bool vdp_known_layout(uint64_t ctx, uint64_t index)
{
    av_channel_layout_copy(&VDP_PTR(vorbis_context, ctx)->avctx->ch_layout,
                           &ff_vorbis_ch_layouts[index]);
    return true;
}

bool vdp_rate(uint64_t ctx, uint64_t samplerate)
{
    VDP_PTR(vorbis_context, ctx)->avctx->sample_rate = samplerate;
    return true;
}

bool vdp_setup(uint64_t ctx, uint64_t *status)
{
    *status = vorbis_parse_setup_hdr(VDP_PTR(vorbis_context, ctx));
    return true;
}

bool vdp_new_buffer(uint64_t job, uint64_t length, uint64_t *status)
{
    VorbisFrameJob *j = VDP_PTR(VorbisFrameJob, job);
    j->frame->nb_samples = length;
    *status = ff_get_buffer(j->av, j->frame, 0);
    return true;
}

bool vdp_order(uint64_t channels, uint64_t index, uint64_t *plane)
{
    *plane = ff_vorbis_channel_layout_offsets[channels-1][index];
    return true;
}

bool vdp_route(uint64_t job, uint64_t index, uint64_t channel)
{
    VorbisFrameJob *j = VDP_PTR(VorbisFrameJob, job);
    j->planes[channel] = (float *)j->frame->extended_data[index];
    return true;
}

bool vdp_parse(uint64_t job, uint64_t *samples)
{
    VorbisFrameJob *j = VDP_PTR(VorbisFrameJob, job);
    *samples = vorbis_parse_audio_packet(j->av->priv_data, j->planes);
    return true;
}

bool vdp_skip_samples(uint64_t ctx, uint64_t samples)
{
    vorbis_context *vc = VDP_PTR(vorbis_context, ctx);
    vc->first_frame = 1;
    vc->avctx->internal->skip_samples = samples;
    return true;
}

bool vdp_publish(uint64_t job, uint64_t samples)
{
    VorbisFrameJob *j = VDP_PTR(VorbisFrameJob, job);
    j->frame->nb_samples = samples;
    *j->got = 1;
    return true;
}

static int vorbis_decode_frame(AVCodecContext *avctx, AVFrame *frame,
                               int *got_frame, AVPacket *packet)
{
    vorbis_context *vc = avctx->priv_data;
    float *planes[255];
    VorbisFrameJob job = { avctx, frame, got_frame, planes };
    uint64_t status;
    return vive_vdp_frame(VDP_WORD(&job), VDP_WORD(vc), packet->data, packet->size,
                          !!vc->channel_residues, !!vc->modes, vc->audio_channels,
                          vc->blocksize[1], vc->first_frame, AVERROR_INVALIDDATA, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

#undef VDP_WORD
#undef VDP_PTR
