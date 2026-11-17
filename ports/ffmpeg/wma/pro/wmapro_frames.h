/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wmapro.h"
static int decode_tilehdr(WMAProDecodeCtx *s)
{
    uint8_t records[WMAPRO_MAX_CHANNELS * 132], scratch[WMAPRO_MAX_CHANNELS * 4];
    uint64_t next, ok;
    GetBitContext *g = &s->gb;
    av_assert0(vive_wmapro_tiles(g->buffer, ((g->size_in_bits + 7u) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE,
        records, sizeof(records), scratch, sizeof(scratch), get_bits_count(g), g->size_in_bits,
        s->samples_per_frame, s->min_samples_per_subframe, s->max_num_subframes, s->nb_channels,
        s->subframe_len_bits, s->max_subframe_len_bit, &next, &ok));
    skip_bits_long(g, next - get_bits_count(g));
    for (int ch = 0; ch < s->nb_channels; ++ch) {
        const uint8_t *r = records + ch * 132;
        WMAProChannelCtx *c = &s->channel[ch];
        c->num_subframes = r[0];
        for (unsigned i = 0; i < c->num_subframes; ++i) {
            c->subframe_len[i] = AV_RL16(r + 4 + 4 * i);
            c->subframe_offset[i] = AV_RL16(r + 6 + 4 * i);
        }
    }
    return ok ? 0 : AVERROR_INVALIDDATA;
}

static void save_bits(WMAProDecodeCtx *s, GetBitContext *g, int length, int append)
{
    uint64_t next, saved, written, origin, ok;
    av_assert0(vive_wmapro_fragment(g->buffer, ((g->size_in_bits + 7u) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE,
        s->frame_data, sizeof(s->frame_data), get_bits_count(g), g->size_in_bits, (uint64_t)(int64_t)length,
        append, MAX_FRAMESIZE, s->num_saved_bits, s->vive_written, s->frame_offset,
        &next, &saved, &written, &origin, &ok));
    s->num_saved_bits = saved;
    s->vive_written = written;
    s->frame_offset = origin;
    if (!ok) {
        avpriv_request_sample(s->avctx, "Too small input buffer");
        s->packet_loss = 1;
        return;
    }
    skip_bits_long(g, next - get_bits_count(g));
    init_get_bits(&s->gb, s->frame_data, s->num_saved_bits);
    skip_bits(&s->gb, s->frame_offset);
}
