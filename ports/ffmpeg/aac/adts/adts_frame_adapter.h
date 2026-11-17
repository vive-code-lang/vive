/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_adts_header.h>

typedef struct ADTSFrame {
    AACDecContext *ac;
    GetBitContext *gb;
    uint8_t layout[MAX_ELEM_ID * 4][3];
    int tags, error;
} ADTSFrame;

static ADTSFrame *adts_frame(uint64_t ref) { return (ADTSFrame *)(uintptr_t)ref; }
static int push_output_configuration(AACDecContext *ac);

bool ff_aac_adts_parse(uint64_t ref, uint64_t *size, uint64_t *blocks, uint64_t *channel,
                       uint64_t *rate, uint64_t *index, uint64_t *object, uint64_t *crc)
{
    ADTSFrame *f = adts_frame(ref);
    AACADTSHeaderInfo h;
    int result = ff_adts_header_parse(f->gb, &h);
    if (result < 0) {
        f->error = result;
        return false;
    }
    *size = result; *blocks = h.num_aac_frames; *channel = h.chan_config;
    *rate = h.sample_rate; *index = h.sampling_index; *object = h.object_type; *crc = h.crc_absent;
    return true;
}
bool ff_aac_adts_multiple(uint64_t ref)
{
    AACDecContext *ac = adts_frame(ref)->ac;
    if (!ac->warned_num_aac_frames)
        avpriv_report_missing_feature(ac->avctx, "More than one AAC RDB per ADTS frame");
    ac->warned_num_aac_frames = 1;
    return true;
}
bool ff_aac_adts_push(uint64_t ref)
{
    push_output_configuration(adts_frame(ref)->ac);
    return true;
}
bool ff_aac_adts_channel(uint64_t ref, uint64_t channel)
{
    adts_frame(ref)->ac->oc[1].m4ac.chan_config = channel;
    return true;
}
bool ff_aac_adts_configs(uint64_t ref, uint64_t *state, uint64_t *channel, uint64_t *rate,
                         uint64_t *trial, uint64_t *dual)
{
    AACDecContext *ac = adts_frame(ref)->ac;
    *state = ac->oc[0].status;
    *channel = ac->oc[0].m4ac.chan_config;
    *rate = ac->oc[0].m4ac.sample_rate;
    *trial = FFMAX(ac->oc[1].status, OC_TRIAL_FRAME);
    *dual = ac->dmono_mode;
    return true;
}
bool ff_aac_adts_layout(uint64_t ref, uint64_t channel)
{
    ADTSFrame *f = adts_frame(ref);
    f->error = ff_aac_set_default_channel_config(f->ac, f->ac->avctx, f->layout, &f->tags, channel);
    return f->error >= 0;
}
bool ff_aac_adts_configure(uint64_t ref, uint64_t trial)
{
    ADTSFrame *f = adts_frame(ref);
    f->error = ff_aac_output_configure(f->ac, f->layout, f->tags, trial, 0);
    return f->error >= 0;
}
bool ff_aac_adts_dual_layout(uint64_t ref)
{
    ADTSFrame *f = adts_frame(ref);
    uint8_t dual[][3] = { { TYPE_SCE, 0, AAC_CHANNEL_FRONT }, { TYPE_SCE, 1, AAC_CHANNEL_FRONT } };
    f->error = -7;
    return ff_aac_output_configure(f->ac, dual, 2, OC_TRIAL_FRAME, 0) == 0;
}
bool ff_aac_adts_publish(uint64_t ref, uint64_t rate, uint64_t index, uint64_t object)
{
    MPEG4AudioConfig *m = &adts_frame(ref)->ac->oc[1].m4ac;
    m->sample_rate = rate;
    m->sampling_index = index;
    m->object_type = object;
    m->frame_length_short = 0;
    return true;
}
bool ff_aac_adts_implicit(uint64_t ref)
{
    MPEG4AudioConfig *m = &adts_frame(ref)->ac->oc[1].m4ac;
    m->sbr = m->ps = -1;
    return true;
}
bool ff_aac_adts_crc(uint64_t ref)
{
    skip_bits(adts_frame(ref)->gb, 16);
    return true;
}

static int checked_adts_frame(AACDecContext *ac, GetBitContext *gb)
{
    ADTSFrame f = { .ac = ac, .gb = gb, .error = AVERROR_INVALIDDATA };
    uint64_t size;
    return vive_aac_adts_frame((uintptr_t)&f, &size) ? (int)size : f.error;
}
