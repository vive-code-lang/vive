/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg native Vorbis encoder, copyright (c) 2006 Oded Shimon. */
#include "vorbis_checked.h"
#include "vorbis_enc_packet_abi.h"
#include "libavutil/intfloat.h"

typedef struct VorbisEncodePacket {
    AVCodecContext *av;
    vorbis_enc_context *enc;
    AVPacket *packet;
    const AVFrame *input;
    PutBitContext bits;
    uint16_t posts[MAX_FLOOR_VALUES];
} VorbisEncodePacket;

static inline VorbisEncodePacket *vep_job(uint64_t handle)
{
    return (VorbisEncodePacket *)(uintptr_t)handle;
}

bool vep_queue_timing(uint64_t handle, uint64_t *status)
{
    VorbisEncodePacket *job = vep_job(handle);
    *status = ff_af_queue_add(&job->enc->afq, job->input);
    return true;
}

bool vep_clone_input(uint64_t handle, uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_clone(vep_job(handle)->input);
    return true;
}

bool vep_enqueue(uint64_t handle, uint64_t frame)
{
    VorbisEncodePacket *job = vep_job(handle);
    ff_bufqueue_add(job->av, &job->enc->bufqueue, (AVFrame *)(uintptr_t)frame);
    return true;
}

bool vep_available(uint64_t handle, uint64_t *count)
{
    *count = vep_job(handle)->enc->bufqueue.available;
    return true;
}

bool vep_allocate_frame(uint64_t *frame)
{
    *frame = (uintptr_t)av_frame_alloc();
    return true;
}

bool vep_frame_buffer(uint64_t handle, uint64_t frame, uint64_t channels, uint64_t samples,
                      uint64_t alignment, uint64_t *status, uint64_t *width)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    f->format = vep_job(handle)->av->sample_fmt;
    f->nb_samples = samples;
    f->ch_layout.order = AV_CHANNEL_ORDER_UNSPEC;
    f->ch_layout.nb_channels = channels;
    *status = av_frame_get_buffer(f, alignment);
    *width = av_get_bytes_per_sample(f->format);
    return true;
}

bool vep_clear_plane(uint64_t frame, uint64_t ch, uint64_t bytes)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    memset(f->extended_data[ch], 0, bytes);
    return true;
}

bool vep_release_frame(uint64_t frame)
{
    AVFrame *f = (AVFrame *)(uintptr_t)frame;
    av_frame_free(&f);
    return true;
}

bool vep_dequeue(uint64_t handle, uint64_t *frame, uint64_t *samples)
{
    AVFrame *f = ff_bufqueue_get(&vep_job(handle)->enc->bufqueue);
    *frame = (uintptr_t)f;
    *samples = f->nb_samples;
    return true;
}

bool vep_read_plane(uint64_t frame, uint64_t channel, uint8_t *dst, size_t bytes)
{
    const AVFrame *f = (const AVFrame *)(uintptr_t)frame;
    memcpy(dst, f->extended_data[channel], bytes);
    return true;
}

bool vep_move_audio(uint64_t handle, uint64_t half, uint64_t subframe, uint64_t channels)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    size_t span = half * channels * sizeof(float);
    if (!vive_vep_move(handle, (uint8_t *)enc->samples, 2 * span,
                       (uint8_t *)enc->saved, span, (uint8_t *)enc->scratch, 2 * span,
                       channels, half, subframe, enc->have_saved))
        return false;
    enc->have_saved = 1;
    return true;
}

bool vep_window_mul(uint64_t handle, uint64_t offset, uint64_t count, uint64_t reverse)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    float *p = enc->samples + offset;
    if (reverse)
        enc->fdsp->vector_fmul_reverse(p, p, enc->win[1], count);
    else
        enc->fdsp->vector_fmul(p, p, enc->win[1], count);
    return true;
}

bool vep_window_scale(uint64_t handle, uint64_t offset, uint64_t count, uint64_t scale)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    float *p = enc->samples + offset;
    enc->fdsp->vector_fmul_scalar(p, p, av_int2float(scale), count);
    return true;
}

bool vep_transform(uint64_t handle, uint64_t channel_offset, uint64_t sample_offset)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    enc->mdct_fn[1](enc->mdct[1], enc->coeffs + channel_offset,
                    enc->samples + sample_offset, sizeof(float));
    return true;
}

bool vep_packet_buffer(uint64_t handle, uint64_t capacity, uint64_t *status)
{
    VorbisEncodePacket *job = vep_job(handle);
    int ret = ff_alloc_packet(job->av, job->packet, capacity);
    if (ret >= 0)
        init_put_bits(&job->bits, job->packet->data, job->packet->size);
    *status = ret;
    return true;
}

bool vep_put_bits(uint64_t handle, uint64_t width, uint64_t value)
{
    put_bits(&vep_job(handle)->bits, width, value);
    return true;
}

bool vep_mode_mapping(uint64_t handle, uint64_t mode, uint64_t *long_block,
                      uint64_t *mapping, uint64_t *pairs)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    *long_block = enc->modes[mode].blockflag;
    *mapping = enc->modes[mode].mapping;
    *pairs = enc->mappings[*mapping].coupling_steps;
    return true;
}

bool vep_channel_submap(uint64_t handle, uint64_t mapping, uint64_t channel, uint64_t *submap)
{
    *submap = vep_job(handle)->enc->mappings[mapping].mux[channel];
    return true;
}

bool vep_submap_floor(uint64_t handle, uint64_t mapping, uint64_t submap, uint64_t *floor)
{
    *floor = vep_job(handle)->enc->mappings[mapping].floor[submap];
    return true;
}

bool vep_submap_residue(uint64_t handle, uint64_t mapping, uint64_t submap, uint64_t *residue)
{
    *residue = vep_job(handle)->enc->mappings[mapping].residue[submap];
    return true;
}

bool vep_fit(uint64_t handle, uint64_t floor, uint64_t offset, uint64_t samples)
{
    VorbisEncodePacket *job = vep_job(handle);
    vorbis_enc_context *enc = job->enc;
    floor_fit(enc, &enc->floors[floor], enc->coeffs + offset, job->posts, samples);
    return true;
}

bool vep_code_floor(uint64_t handle, uint64_t floor, uint64_t offset, uint64_t samples, uint64_t *status)
{
    VorbisEncodePacket *job = vep_job(handle);
    vorbis_enc_context *enc = job->enc;
    *status = floor_encode(enc, &enc->floors[floor], &job->bits, job->posts,
                           enc->floor + offset, samples);
    return true;
}

bool vep_normalize(uint64_t handle, uint64_t count)
{
    vorbis_enc_context *enc = vep_job(handle)->enc;
    size_t bytes = count * sizeof(float);
    return vive_vorbis_normalize((uint8_t *)enc->coeffs, bytes, (const uint8_t *)enc->floor, bytes,
                                 count, HAVE_BIGENDIAN);
}

bool vep_coupling_channels(uint64_t handle, uint64_t mapping, uint64_t pair,
                           uint64_t *magnitude, uint64_t *angle)
{
    vorbis_enc_mapping *map = &vep_job(handle)->enc->mappings[mapping];
    *magnitude = map->magnitude[pair];
    *angle = map->angle[pair];
    return true;
}

bool vep_couple(uint64_t handle, uint64_t magnitude_offset, uint64_t angle_offset, uint64_t samples)
{
    float *coeffs = vep_job(handle)->enc->coeffs;
    size_t bytes = samples * sizeof(float);
    return vive_vorbis_couple((uint8_t *)(coeffs + magnitude_offset), bytes,
                              (uint8_t *)(coeffs + angle_offset), bytes, samples, 0, HAVE_BIGENDIAN);
}

bool vep_residue(uint64_t handle, uint64_t index, uint64_t samples, uint64_t channels,
                 uint64_t *status)
{
    VorbisEncodePacket *job = vep_job(handle);
    vorbis_enc_context *enc = job->enc;
    *status = residue_encode(enc, &enc->residues[index], &job->bits, enc->coeffs, samples, channels);
    return true;
}

bool vep_buffer_error(uint64_t handle)
{
    av_log(vep_job(handle)->av, AV_LOG_ERROR, "output buffer is too small\n");
    return true;
}

bool vep_flush(uint64_t handle)
{
    VorbisEncodePacket *job = vep_job(handle);
    flush_put_bits(&job->bits);
    job->packet->size = put_bytes_output(&job->bits);
    return true;
}

bool vep_take_timing(uint64_t handle, uint64_t samples, uint64_t *duration)
{
    VorbisEncodePacket *job = vep_job(handle);
    ff_af_queue_remove(&job->enc->afq, samples, &job->packet->pts, &job->packet->duration);
    *duration = job->packet->duration;
    return true;
}

bool vep_attach_skip(uint64_t handle, uint64_t bytes, uint64_t offset, uint64_t skip, uint64_t *ok)
{
    uint8_t *side = av_packet_new_side_data(vep_job(handle)->packet, AV_PKT_DATA_SKIP_SAMPLES, bytes);
    if (side)
        AV_WL32(side + offset, skip);
    *ok = !!side;
    return true;
}

static int vorbis_encode_frame(AVCodecContext *avctx, AVPacket *packet, const AVFrame *frame,
                               int *got_packet)
{
    vorbis_enc_context *enc = avctx->priv_data;
    VorbisEncodePacket job = { .av = avctx, .enc = enc, .packet = packet, .input = frame };
    uint64_t status, emitted;
    if (!vive_vep_packet((uintptr_t)&job, frame != NULL, enc->afq.remaining_samples,
                         enc->log2_blocksize[1], avctx->frame_size, enc->channels, enc->nmodes,
                         AVERROR(ENOMEM), AVERROR(EINVAL), &status, &emitted))
        return AVERROR_INVALIDDATA;
    if (emitted)
        *got_packet = 1;
    return (int)status;
}
