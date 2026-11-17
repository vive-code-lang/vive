/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "av1_vt_api.h"

CFDataRef ff_videotoolbox_av1c_extradata_create(AVCodecContext *avctx)
{
    const AV1DecContext *s = avctx->priv_data;
    const AV1RawSequenceHeader *seq = s->raw_seq;
    if (!seq) return NULL;
    const AV1RawColorConfig *c = &seq->color_config;
    size_t size = s->seq_data_ref->size;
    uint8_t *bytes = av_malloc(size + 4);
    if (!bytes) return NULL;
    bool ok = vive_av1_vt_record(seq->seq_profile, seq->seq_level_idx[0], seq->seq_tier[0], c->high_bitdepth,
                                 c->twelve_bit, c->mono_chrome, c->subsampling_x, c->subsampling_y,
                                 c->chroma_sample_position, seq->initial_display_delay_present_flag,
                                 seq->initial_display_delay_minus_1[0], s->seq_data_ref->data, size, bytes, size+4);
    CFDataRef result = ok ? CFDataCreate(kCFAllocatorDefault, bytes, size+4) : NULL;
    av_free(bytes);
    return result;
}

bool ff_vive_av1vt_reset(uint64_t job)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)job;
    VTContext *vt = avctx->internal->hwaccel_priv_data;
    vt->bitstream_size = 0;
    return true;
}

bool ff_vive_av1vt_append(uint64_t job, uint64_t i)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)job;
    const AV1DecContext *s = avctx->priv_data;
    const CodedBitstreamUnit *u = &s->current_obu.units[i];
    ff_videotoolbox_buffer_append(avctx->internal->hwaccel_priv_data, u->data, u->data_size);
    return true;
}

bool ff_vive_av1vt_decode(uint64_t job, uint64_t *status)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)job;
    const AV1DecContext *s = avctx->priv_data;
    *status = ff_videotoolbox_common_end_frame(avctx, s->cur_frame.f);
    return true;
}

static int videotoolbox_av1_end_frame(AVCodecContext *avctx)
{
    const AV1DecContext *s = avctx->priv_data;
    uint64_t status;
    return vive_av1_vt_submit((uintptr_t)avctx, s->start_unit, s->nb_unit, &status) ? (int)status : AVERROR_BUG;
}
