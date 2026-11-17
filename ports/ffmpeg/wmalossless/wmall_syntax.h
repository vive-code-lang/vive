/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "wmall.h"
#define WMALL_INPUT(g) (g)->buffer, (((g)->size_in_bits + 7u) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE
#define WMALL_CURSOR(g) get_bits_count(g), (g)->size_in_bits
#define WMALL_BYTES(x) (uint8_t *)(x), sizeof(x)

static void decode_ac_filter(WmallDecodeCtx *s)
{
    uint64_t next, order, scaling;
    av_assert0(vive_wmall_ac_header(WMALL_INPUT(&s->gb), WMALL_BYTES(s->acfilter_coeffs),
        WMALL_CURSOR(&s->gb), HAVE_BIGENDIAN, &next, &order, &scaling));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    s->acfilter_order = order;
    s->acfilter_scaling = scaling;
}

static void decode_mclms(WmallDecodeCtx *s)
{
    uint64_t next, order, scaling;
    av_assert0(vive_wmall_mclms_header(WMALL_INPUT(&s->gb), WMALL_BYTES(s->mclms_coeffs), WMALL_BYTES(s->mclms_coeffs_cur),
        WMALL_CURSOR(&s->gb), s->num_channels,HAVE_BIGENDIAN, &next, &order, &scaling));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    s->mclms_order = order;
    s->mclms_scaling = scaling;
}

static void decode_lpc(WmallDecodeCtx *s)
{
    uint64_t next, order, scaling, integer;
    av_assert0(vive_wmall_lpc_header(WMALL_INPUT(&s->gb), WMALL_BYTES(s->lpc_coefs),
        WMALL_CURSOR(&s->gb), s->num_channels,HAVE_BIGENDIAN, &next, &order, &scaling, &integer));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    s->lpc_order = order;
    s->lpc_scaling = scaling;
    s->lpc_intbits = integer;
}

static int decode_cdlms(WmallDecodeCtx *s)
{
    uint64_t next, accepted;
    av_assert0(vive_wmall_cdlms_header(WMALL_INPUT(&s->gb), WMALL_BYTES(s->cdlms), WMALL_BYTES(s->cdlms_ttl),
        WMALL_CURSOR(&s->gb), s->num_channels,sizeof(s->cdlms[0][0]),(uint8_t *)s->cdlms[0][0].coefs - (uint8_t *)&s->cdlms[0][0],HAVE_BIGENDIAN, &next, &accepted));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    return accepted ? 0 : AVERROR_INVALIDDATA;
}

static int decode_channel_residues(WmallDecodeCtx *s, int ch, int count)
{
    uint64_t next, accepted, transient, position, counter, average;
    av_assert0(vive_wmall_residues(WMALL_INPUT(&s->gb), WMALL_BYTES(s->channel_residues[ch]),
        WMALL_CURSOR(&s->gb), count,s->samples_per_frame,s->bits_per_sample,s->seekable_tile,s->do_inter_ch_decorr,s->movave_scaling,s->channel[ch].transient_counter,s->transient_pos[ch],s->ave_sum[ch],HAVE_BIGENDIAN, &next, &accepted, &transient, &position, &counter, &average));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    s->transient[ch] = transient;
    s->transient_pos[ch] = position;
    s->channel[ch].transient_counter = counter;
    s->ave_sum[ch] = average;
    return accepted ? 0 : -1;
}

static void wmall_read_raw(WmallDecodeCtx *s, int ch, int count, int bits)
{
    uint64_t next;
    av_assert0(vive_wmall_raw_plane(WMALL_INPUT(&s->gb), WMALL_BYTES(s->channel_residues[ch]),
        WMALL_CURSOR(&s->gb), count,bits,HAVE_BIGENDIAN, &next));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
}

static int decode_tilehdr(WmallDecodeCtx *s)
{
    uint8_t tiles[WMALL_MAX_CHANNELS * 132], progress[WMALL_MAX_CHANNELS * 4];
    uint64_t next, accepted;
    av_assert0(vive_wmall_tiles(WMALL_INPUT(&s->gb), tiles, sizeof(tiles), progress, sizeof(progress),
        WMALL_CURSOR(&s->gb), s->samples_per_frame, s->min_samples_per_subframe,
        s->max_num_subframes, s->num_channels, &next, &accepted));
    skip_bits_long(&s->gb, next - get_bits_count(&s->gb));
    for (int ch = 0; ch < s->num_channels; ++ch) {
        const uint8_t *r = tiles + 132 * ch;
        WmallChannelCtx *c = &s->channel[ch];
        c->num_subframes = r[0];
        for (unsigned i = 0; i < c->num_subframes; ++i) {
            c->subframe_len[i] = AV_RL16(r + 4 + 4 * i);
            c->subframe_offsets[i] = AV_RL16(r + 6 + 4 * i);
        }
    }
    return accepted ? 0 : AVERROR_INVALIDDATA;
}
