/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_aac_frame.h>

typedef struct ChannelStream {
    AACDecContext *ac;
    GetBitContext *gb;
    SingleChannelElement *ch;
    ChannelElement *pair;
    Pulse pulse;
    int error;
} ChannelStream;

static ChannelStream *channel_stream(uint64_t ref) { return (ChannelStream *)(uintptr_t)ref; }

static bool stream_result(ChannelStream *s, int result)
{
    if (result >= 0)
        return true;
    s->error = result;
    return false;
}

bool ff_aac_stream_bits(uint64_t job, uint64_t width, uint64_t *bits)
{
    ChannelStream *s = channel_stream(job);
    *bits = get_bits(s->gb, width);
    return true;
}

bool ff_aac_stream_skip(uint64_t job, uint64_t width)
{
    ChannelStream *s = channel_stream(job);
    skip_bits_long(s->gb, width);
    return true;
}

bool ff_aac_stream_info(uint64_t job, uint64_t pair)
{
    ChannelStream *s = channel_stream(job);
    int err = decode_ics_info(s->ac, &s->ch->ics, s->gb);
    return stream_result(s, pair && err ? AVERROR_INVALIDDATA : err);
}

bool ff_aac_stream_sections(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    return stream_result(s, decode_band_types(s->ac, s->ch, s->gb));
}

bool ff_aac_stream_scalefactors(uint64_t job, uint64_t gain)
{
    ChannelStream *s = channel_stream(job);
    return stream_result(s, decode_scalefactors(s->ac, s->ch, s->gb, gain));
}

bool ff_aac_stream_dequant(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    s->ac->dsp.dequant_scalefactors(s->ch);
    return true;
}

bool ff_aac_stream_window_mode(uint64_t job, uint64_t *mode)
{
    ChannelStream *s = channel_stream(job);
    *mode = s->ch->ics.window_sequence[0];
    return true;
}

bool ff_aac_stream_pulse(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    IndividualChannelStream *ics = &s->ch->ics;
    if (decode_pulses(&s->pulse, s->gb, ics->swb_offset, ics->num_swb)) {
        av_log(s->ac->avctx, AV_LOG_ERROR, "Pulse data corrupt or invalid.\n");
        return false;
    }
    return true;
}

bool ff_aac_stream_set_tns(uint64_t job, uint64_t present)
{
    ChannelStream *s = channel_stream(job);
    s->ch->tns.present = present;
    return true;
}

bool ff_aac_stream_tns(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    return stream_result(s, ff_aac_decode_tns(s->ac, &s->ch->tns, s->gb, &s->ch->ics));
}

bool ff_aac_stream_warning(uint64_t job, uint64_t code)
{
    ChannelStream *s = channel_stream(job);
    if (code == 0)
        av_log(s->ac->avctx, AV_LOG_ERROR, "Pulse tool not allowed in eight short sequence.\n");
    else if (code == 3)
        av_log(s->ac->avctx, AV_LOG_ERROR, "ms_present = 3 is reserved.\n");
    else if (!s->ac->warned_gain_control) {
        avpriv_report_missing_feature(s->ac->avctx, "Gain control");
        s->ac->warned_gain_control = 1;
    }
    return true;
}

bool ff_aac_stream_spectrum(uint64_t job, uint64_t pulse)
{
    ChannelStream *s = channel_stream(job);
    return stream_result(s, s->ac->proc.decode_spectrum_and_dequant(s->ac, s->gb, pulse ? &s->pulse : NULL, s->ch));
}

bool ff_aac_stream_predict(uint64_t job, uint64_t side)
{
    ChannelStream *s = channel_stream(job);
    s->ac->dsp.apply_prediction(s->ac, &s->ch[side]);
    return true;
}

bool ff_aac_stream_reset(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    memset(s->ch->sfo, 0, sizeof(s->ch->sfo));
    s->ch->tns.present = 0;
    return true;
}

bool ff_aac_pair_share_window(uint64_t job, uint64_t *predicted)
{
    ChannelStream *s = channel_stream(job);
    SingleChannelElement *ch = s->ch;
    int saved = ch[1].ics.use_kb_window[0];
    ch[1].ics = ch[0].ics;
    ch[1].ics.use_kb_window[1] = saved;
    *predicted = ch[1].ics.predictor_present;
    return true;
}

bool ff_aac_pair_ltp(uint64_t job, uint64_t present)
{
    ChannelStream *s = channel_stream(job);
    IndividualChannelStream *ics = &s->ch[1].ics;
    ics->ltp.present = present;
    if (present)
        decode_ltp(s->ac, &ics->ltp, s->gb, ics->max_sfb);
    return true;
}

bool ff_aac_pair_read_mask(uint64_t job, uint64_t *mode)
{
    ChannelStream *s = channel_stream(job);
#if CONFIG_LIBVIVE_AAC_CLASSIC
    *mode = read_stereo_mode(s->pair, s->gb);
#else
    *mode = get_bits(s->gb, 2);
    if (*mode == 1 || *mode == 2)
        decode_mid_side_stereo(s->pair, s->gb, *mode);
#endif
    return true;
}

bool ff_aac_pair_single(uint64_t job, uint64_t side, uint64_t common)
{
    ChannelStream *s = channel_stream(job);
    return stream_result(s, ff_aac_decode_ics(s->ac, &s->ch[side], s->gb, common, 0));
}

bool ff_aac_pair_mid_side(uint64_t job)
{
    ChannelStream *s = channel_stream(job);
    s->ac->dsp.apply_mid_side_stereo(s->ac, s->pair);
    return true;
}

bool ff_aac_pair_intensity(uint64_t job, uint64_t mode)
{
    ChannelStream *s = channel_stream(job);
    s->ac->dsp.apply_intensity_stereo(s->ac, s->pair, mode);
    return true;
}

int ff_aac_decode_ics(AACDecContext *ac, SingleChannelElement *ch, GetBitContext *gb, int common, int scale)
{
    ChannelStream s = { .ac = ac, .ch = ch, .gb = gb, .error = AVERROR_INVALIDDATA };
    return vive_aac_frame_ics((uintptr_t)&s, ac->oc[1].m4ac.object_type, common, scale) ? 0 : s.error;
}

static int decode_cpe(AACDecContext *ac, GetBitContext *gb, ChannelElement *pair)
{
    ChannelStream s = { .ac = ac, .gb = gb, .ch = pair->ch, .pair = pair, .error = AVERROR_INVALIDDATA };
    return vive_aac_frame_pair((uintptr_t)&s, ac->oc[1].m4ac.object_type) ? 0 : s.error;
}
