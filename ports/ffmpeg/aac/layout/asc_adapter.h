/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LAYOUT_ASC_ADAPTER_H
#define VIVE_AAC_LAYOUT_ASC_ADAPTER_H
#include "vive_aac_layout.h"

typedef struct ViveAACASC {
    AACDecContext *ac;
    AVCodecContext *avctx;
    OutputConfiguration *oc;
    MPEG4AudioConfig *m4ac;
    const MPEG4AudioConfig *prior;
    GetBitContext *gb;
    uint8_t (*layout)[3];
    const uint8_t *data;
    int tags, alignment, sync;
} ViveAACASC;

static inline ViveAACASC *vive_aac_asc_job(uint64_t value)
{
    return (ViveAACASC *)(uintptr_t)value;
}

#define AACASC_LEAF(name, ...) \
    bool ff_vive_aacasc_##name(__VA_ARGS__); bool ff_vive_aacasc_##name(__VA_ARGS__)

AACASC_LEAF(bits, uint64_t job, uint64_t width, uint64_t *value)
{
    GetBitContext *gb = vive_aac_asc_job(job)->gb;
    *value = width == 1 ? get_bits1(gb) : get_bits(gb, width);
    return true;
}

AACASC_LEAF(skip, uint64_t job, uint64_t width)
{
    skip_bits_long(vive_aac_asc_job(job)->gb, width);
    return true;
}

AACASC_LEAF(remaining, uint64_t job, uint64_t *count)
{
    *count = get_bits_left(vive_aac_asc_job(job)->gb);
    return true;
}

AACASC_LEAF(position, uint64_t job, uint64_t *count)
{
    *count = get_bits_count(vive_aac_asc_job(job)->gb);
    return true;
}

AACASC_LEAF(error, uint64_t kind, uint64_t *status)
{
    *status = kind == 0 ? AVERROR_INVALIDDATA : kind == 1 ? AVERROR_PATCHWELCOME : AVERROR(ENOSYS);
    return true;
}

AACASC_LEAF(message, uint64_t job, uint64_t kind, uint64_t detail)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    switch (kind) {
    case 0: avpriv_report_missing_feature(j->avctx, "SBR with 960 frame length"); break;
    case 1: avpriv_report_missing_feature(j->avctx, "AAC data resilience (flags %x)", (int)detail); break;
    case 2: avpriv_report_missing_feature(j->avctx, "epConfig %d", (int)detail); break;
    case 3: avpriv_report_missing_feature(j->avctx, "Low Delay SBR"); break;
    case 4: av_log(j->avctx, AV_LOG_ERROR, overread_err); break;
    case 5: av_log(j->avctx, AV_LOG_ERROR, "invalid sampling rate index %d\n", (int)detail); break;
    case 6: av_log(j->avctx, AV_LOG_ERROR, "invalid low delay sampling rate index %d\n", (int)detail); break;
    case 7: avpriv_report_missing_feature(j->avctx, "Audio object type %s%d",
                                          j->m4ac->sbr == 1 ? "SBR+" : "", (int)detail); break;
    case 8: av_log(j->avctx, AV_LOG_ERROR, "Audio specific config size is invalid\n"); break;
    }
    return true;
}

AACASC_LEAF(object, uint64_t job, uint64_t *type)
{
    *type = vive_aac_asc_job(job)->m4ac->object_type;
    return true;
}

AACASC_LEAF(rate, uint64_t job, uint64_t *index)
{
    *index = vive_aac_asc_job(job)->m4ac->sampling_index;
    return true;
}

AACASC_LEAF(extensions, uint64_t job, uint64_t *sbr, uint64_t *ps)
{
    const MPEG4AudioConfig *m = vive_aac_asc_job(job)->m4ac;
    *sbr = m->sbr;
    *ps = m->ps;
    return true;
}

AACASC_LEAF(set_extensions, uint64_t job, uint64_t sbr, uint64_t ps)
{
    MPEG4AudioConfig *m = vive_aac_asc_job(job)->m4ac;
    m->sbr = sbr;
    m->ps = ps;
    return true;
}

AACASC_LEAF(short, uint64_t job, uint64_t value)
{
    vive_aac_asc_job(job)->m4ac->frame_length_short = value;
    return true;
}

AACASC_LEAF(warned_short, uint64_t job)
{
    vive_aac_asc_job(job)->ac->warned_960_sbr = 1;
    return true;
}

AACASC_LEAF(pce, uint64_t job, uint64_t alignment, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    j->tags = decode_pce(j->avctx, j->m4ac, j->layout, j->gb, alignment);
    *status = j->tags;
    return true;
}

AACASC_LEAF(default, uint64_t job, uint64_t channel, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *status = ff_aac_set_default_channel_config(j->ac, j->avctx, j->layout, &j->tags, channel);
    return true;
}

AACASC_LEAF(channels, uint64_t job, uint64_t *channels)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *channels = count_channels(j->layout, j->tags);
    return true;
}

AACASC_LEAF(output, uint64_t job, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *status = ff_aac_output_configure(j->ac, j->layout, j->tags, OC_GLOBAL_HDR, 0);
    return true;
}

static int decode_ga_specific_config(AACDecContext *ac, AVCodecContext *avctx,
                                     GetBitContext *gb, int alignment,
                                     MPEG4AudioConfig *m4ac, int channel)
{
    uint8_t layout[MAX_ELEM_ID * 4][3];
    ViveAACASC j = { .ac = ac, .avctx = avctx, .m4ac = m4ac, .gb = gb, .layout = layout };
    uint64_t status;
    return vive_aac_layout_ga((uintptr_t)&j, alignment, channel, !!ac, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

static int decode_eld_specific_config(AACDecContext *ac, AVCodecContext *avctx,
                                      GetBitContext *gb, MPEG4AudioConfig *m4ac, int channel)
{
    uint8_t layout[MAX_ELEM_ID * 4][3];
    ViveAACASC j = { .ac = ac, .avctx = avctx, .m4ac = m4ac, .gb = gb, .layout = layout };
    uint64_t status;
    return vive_aac_layout_eld((uintptr_t)&j, channel, !!ac, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

AACASC_LEAF(header, uint64_t job, uint64_t sync, uint64_t *consumed)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    GetBitContext trial = *j->gb;
    *consumed = ff_mpeg4audio_get_config_gb(j->m4ac, &trial, sync, j->avctx);
    return true;
}

AACASC_LEAF(restore, uint64_t job)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *j->m4ac = *j->prior;
    return true;
}

AACASC_LEAF(body, uint64_t job, uint64_t kind, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    int channel = j->m4ac->chan_config;
    switch (kind) {
    case 0: *status = decode_ga_specific_config(j->ac, j->avctx, j->gb, j->alignment, j->m4ac, channel); break;
    case 1: *status = decode_eld_specific_config(j->ac, j->avctx, j->gb, j->m4ac, channel); break;
#if CONFIG_AAC_DECODER
    case 2: *status = ff_aac_usac_config_decode(j->ac, j->avctx, j->gb, j->oc, channel); break;
#endif
    }
    return true;
}

AACASC_LEAF(debug_config, uint64_t job)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    MPEG4AudioConfig *m = j->m4ac;
    ff_dlog(j->avctx, "AOT %d chan config %d sampling index %d (%d) SBR %d PS %d\n",
            m->object_type, m->chan_config, m->sampling_index, m->sample_rate, m->sbr, m->ps);
    return true;
}

static int decode_audio_specific_config_gb(AACDecContext *ac, AVCodecContext *avctx,
                                           OutputConfiguration *oc, GetBitContext *gb,
                                           int alignment, int sync)
{
    MPEG4AudioConfig prior = oc->m4ac;
    ViveAACASC j = { .ac = ac, .avctx = avctx, .oc = oc, .m4ac = &oc->m4ac, .prior = &prior,
                     .gb = gb, .alignment = alignment };
    uint64_t status;
    return vive_aac_layout_asc((uintptr_t)&j, sync, CONFIG_AAC_DECODER, &status)
           ? (int)status : AVERROR_INVALIDDATA;
}

AACASC_LEAF(debug_bytes, uint64_t job, uint64_t count)
{
#ifdef DEBUG
    ViveAACASC *j = vive_aac_asc_job(job);
    ff_dlog(j->avctx, "audio specific config size %d\n", (int)count);
    for (uint64_t i = 0; i < count; i++)
        ff_dlog(j->avctx, "%02x ", j->data[i]);
    ff_dlog(j->avctx, "\n");
#endif
    return true;
}

AACASC_LEAF(open, uint64_t job, uint64_t size, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *status = init_get_bits(j->gb, j->data, size);
    return true;
}

AACASC_LEAF(decode, uint64_t job, uint64_t *status)
{
    ViveAACASC *j = vive_aac_asc_job(job);
    *status = decode_audio_specific_config_gb(j->ac, j->avctx, j->oc, j->gb, 0, j->sync);
    return true;
}

static int decode_audio_specific_config(AACDecContext *ac, AVCodecContext *avctx, OutputConfiguration *oc,
                                        const uint8_t *data, int64_t bit_size, int sync)
{
    GetBitContext gb;
    ViveAACASC j = { .ac = ac, .avctx = avctx, .oc = oc, .gb = &gb, .data = data, .sync = sync };
    uint64_t status;
    return vive_aac_layout_asc_buffer((uintptr_t)&j, bit_size, &status) ? (int)status : AVERROR_INVALIDDATA;
}

#undef AACASC_LEAF
#endif
