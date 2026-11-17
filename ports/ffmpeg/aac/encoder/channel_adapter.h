/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "encoder_abi.h"

typedef struct {
    PutBitContext *pb;
    AACEncContext *s;
    SingleChannelElement *sce;
    Pulse *pulse;
} AACChannelWriter;

static AACChannelWriter *channel_writer(uint64_t ref) { return (void *)(uintptr_t)ref; }

bool ff_vive_aace_put(uint64_t ref, uint64_t n, uint64_t value)
{
    put_bits(channel_writer(ref)->pb, n, value);
    return true;
}

bool ff_vive_aace_count(uint64_t ref, uint64_t *result)
{
    *result = put_bits_count(channel_writer(ref)->pb);
    return true;
}

bool ff_vive_aace_scale_at(uint64_t ref, uint64_t index, uint64_t *kind, uint64_t *gain)
{
    SingleChannelElement *sce = channel_writer(ref)->sce;
    *kind = sce->band_type[index];
    *gain = sce->sf_idx[index];
    return true;
}

bool ff_vive_aace_scale_code(uint64_t ref, uint64_t index)
{
    put_bits(channel_writer(ref)->pb, ff_aac_scalefactor_bits[index], ff_aac_scalefactor_code[index]);
    return true;
}

bool ff_vive_aace_pulse_at(uint64_t ref, uint64_t index, uint64_t *pos, uint64_t *amp)
{
    const Pulse *pulse = channel_writer(ref)->pulse;
    *pos = pulse->pos[index];
    *amp = pulse->amp[index];
    return true;
}

bool ff_vive_aace_band_setup(uint64_t ref)
{
    AACChannelWriter *writer = channel_writer(ref);
    writer->s->coder->set_special_band_scalefactors(writer->s, writer->sce);
    return true;
}

bool ff_vive_aace_band_group(uint64_t ref, uint64_t window, uint64_t length)
{
    AACChannelWriter *writer = channel_writer(ref);
    writer->s->coder->encode_window_bands_info(writer->s, writer->sce, window, length, writer->s->lambda);
    return true;
}

bool ff_vive_aace_quantize(uint64_t ref, uint64_t start, uint64_t size, uint64_t index, uint64_t window)
{
    AACChannelWriter *writer = channel_writer(ref);
    SingleChannelElement *sce = writer->sce;
    writer->s->coder->quantize_and_encode_band(writer->s, writer->pb, &sce->coeffs[start], NULL,
                                               size, sce->sf_idx[index], sce->band_type[index],
                                               writer->s->lambda, sce->ics.window_clipping[window]);
    return true;
}

static void put_ics_info(AACEncContext *s, IndividualChannelStream *ics)
{
    AACChannelWriter w = { .pb = &s->pb };
    av_assert0(vive_aace_ics((uintptr_t)&w, ics->window_sequence[0], ics->use_kb_window[0],
                             ics->max_sfb, ics->group_len, sizeof(ics->group_len)));
}

static void encode_ms_info(PutBitContext *pb, ChannelElement *cpe)
{
    AACChannelWriter w = { .pb = pb };
    const IndividualChannelStream *ics = &cpe->ch[0].ics;
    av_assert0(vive_aace_ms((uintptr_t)&w, cpe->ms_mode, ics->num_windows, ics->max_sfb,
                            ics->group_len, sizeof(ics->group_len), cpe->ms_mask, sizeof(cpe->ms_mask)));
}

static void adjust_frame_information(ChannelElement *cpe, int chans)
{
    for (int ch = 0; ch < chans; ch++) {
        SingleChannelElement *sce = &cpe->ch[ch];
        IndividualChannelStream *ics = &sce->ics;
        uint64_t max_band;
        sce->pulse.num_pulse = 0;
        av_assert0(vive_aace_groups(ics->num_windows, ics->num_swb, ics->group_len,
                                    sizeof(ics->group_len), sce->zeroes, sizeof(sce->zeroes), &max_band));
        ics->max_sfb = max_band;
    }
    if (chans == 2 && cpe->common_window) {
        IndividualChannelStream *ics = &cpe->ch[0].ics;
        uint64_t mode;
        ics->max_sfb = cpe->ch[1].ics.max_sfb = FFMAX(ics->max_sfb, cpe->ch[1].ics.max_sfb);
        av_assert0(vive_aace_ms_mode(ics->num_windows, ics->max_sfb, cpe->ms_mask, sizeof(cpe->ms_mask), &mode));
        cpe->ms_mode = mode;
    }
}

bool ff_vive_aace_channel_ics(uint64_t ref)
{
    AACChannelWriter *w = channel_writer(ref);
    put_ics_info(w->s, &w->sce->ics);
    return true;
}

bool ff_vive_aace_channel_bands(uint64_t ref)
{
    AACChannelWriter *w = channel_writer(ref);
    IndividualChannelStream *ics = &w->sce->ics;
    return vive_aace_band_info(ref, !!w->s->coder->set_special_band_scalefactors, ics->num_windows,
                               ics->group_len, sizeof(ics->group_len));
}

bool ff_vive_aace_channel_scales(uint64_t ref)
{
    SingleChannelElement *sce = channel_writer(ref)->sce;
    IndividualChannelStream *ics = &sce->ics;
    return vive_aace_scales(ref, ics->num_windows, ics->max_sfb, ics->group_len, sizeof(ics->group_len),
                            sce->zeroes, sizeof(sce->zeroes), sce->sf_idx[0]);
}

bool ff_vive_aace_channel_pulse(uint64_t ref)
{
    Pulse *p = channel_writer(ref)->pulse;
    return vive_aace_pulse(ref, p->num_pulse, p->start);
}

bool ff_vive_aace_channel_tns(uint64_t ref)
{
    AACChannelWriter *w = channel_writer(ref);
    w->s->coder->encode_tns_info(w->s, w->sce);
    return true;
}

bool ff_vive_aace_channel_spectrum(uint64_t ref)
{
    SingleChannelElement *sce = channel_writer(ref)->sce;
    IndividualChannelStream *ics = &sce->ics;
    return vive_aace_spectrum(ref, ics->num_windows, ics->max_sfb, ics->group_len, sizeof(ics->group_len),
                              sce->zeroes, sizeof(sce->zeroes), ics->swb_sizes, ics->num_swb);
}

static int encode_individual_channel(AVCodecContext *avctx, AACEncContext *s, SingleChannelElement *sce,
                                     int common_window)
{
    AACChannelWriter w = { &s->pb, s, sce, &sce->pulse };
    av_assert0(vive_aace_channel((uintptr_t)&w, sce->sf_idx[0], common_window, !!sce->tns.present,
                                 !!s->coder->encode_tns_info));
    return 0;
}

static void put_bitstream_info(AACEncContext *s, const char *name)
{
    AACChannelWriter w = { .pb = &s->pb };
    av_assert0(vive_aace_fill((uintptr_t)&w, (const uint8_t *)name, strlen(name)));
}
