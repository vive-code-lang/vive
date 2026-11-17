/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_aac_scale.h"

static int vive_decode_sections(AACDecContext *ac, SingleChannelElement *sce,
                                GetBitContext *gb)
{
    const IndividualChannelStream *ics = &sce->ics;
    uint64_t end, reason, stop;
    int start = get_bits_count(gb);
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    size_t bytes = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;

    if (!vive_aac_sections(gb->buffer, bytes, start, gb->size_in_bits, cap,
                           ics->window_sequence[0] == EIGHT_SHORT_SEQUENCE,
                           ics->num_window_groups, ics->max_sfb,
                           (uint8_t *)sce->band_type, sizeof(sce->band_type),
                           sizeof(sce->band_type[0]), HAVE_BIGENDIAN,
                           &end, &reason, &stop))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)end - start);
    switch (reason) {
    case 0: return 0;
    case 1: av_log(ac->avctx, AV_LOG_ERROR, "invalid band type\n"); break;
    case 2: av_log(ac->avctx, AV_LOG_ERROR, "decode_band_types: " overread_err); break;
    case 3: av_log(ac->avctx, AV_LOG_ERROR, "Number of bands (%d) exceeds limit (%d).\n",
                   (int)stop, ics->max_sfb); break;
    }
    return AVERROR_INVALIDDATA;
}

bool ff_vive_aac_scale_clip(uint64_t ctx, uint64_t reader, uint64_t pos, uint64_t book,
                            uint64_t raw, uint64_t clipped, uint64_t *resume)
{
    AVCodecContext *avctx = (AVCodecContext *)(uintptr_t)ctx;
    GetBitContext *gb = (GetBitContext *)(uintptr_t)reader;
    skip_bits_long(gb, (int)pos - get_bits_count(gb));
    if (book == NOISE_BT)
        avpriv_request_sample(avctx,
                              "If you heard an audible artifact, there may be a bug in the decoder. "
                              "Clipped noise gain (%d -> %d)", (int)raw, (int)clipped);
    else
        avpriv_request_sample(avctx,
                              "If you heard an audible artifact, there may be a bug in the decoder. "
                              "Clipped intensity stereo position (%d -> %d)", (int)raw, (int)clipped);
    *resume = get_bits_count(gb);
    return true;
}

static int vive_decode_scalefactors(AACDecContext *ac, SingleChannelElement *sce,
                                    GetBitContext *gb, unsigned int global_gain)
{
    const IndividualChannelStream *ics = &sce->ics;
    uint64_t end, invalid, invalid_gain;
    int start = get_bits_count(gb);
    int64_t cap = UNCHECKED_BITSTREAM_READER ? -1 : gb->size_in_bits_plus8;
    size_t bytes = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;

    if (!vive_aac_scalefactors(gb->buffer, bytes, start, cap,
                               (const uint8_t *)ff_vlc_scalefactors, sizeof(ff_vlc_scalefactors),
                               (const uint8_t *)sce->band_type, sizeof(sce->band_type),
                               (uint8_t *)sce->sfo, sizeof(sce->sfo), (uintptr_t)ac->avctx, (uintptr_t)gb,
                               ics->num_window_groups * ics->max_sfb, sizeof(sce->band_type[0]),
                               HAVE_BIGENDIAN, global_gain, &end, &invalid, &invalid_gain))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)end - get_bits_count(gb));
    if (invalid) {
        av_log(ac->avctx, AV_LOG_ERROR, "Scalefactor (%d) out of range.\n", (int)invalid_gain);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}
