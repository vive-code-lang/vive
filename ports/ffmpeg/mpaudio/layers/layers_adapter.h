/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "layers_api.h"

/* Allocation and scalefactor selection end exactly at the protected region.
   Keep the original bitreader position and CRC error/logging behavior visible
   to the common decoder before committing subband samples. */
static int vive_mpa_decode_subbands(MPADecodeContext *s)
{
    uint8_t entries[2 * 32 * 4];
    size_t bytes = get_bits_bytesize(&s->gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t start = get_bits_count(&s->gb);
    uint64_t limit = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : s->gb.size_in_bits + 8U;
    uint64_t next, covered, bands, bound, final, frames;
    if (!vive_mpa_layer_plan(s->gb.buffer, bytes, entries, sizeof(entries), start, limit, s->layer,
                             s->nb_channels, s->mode, s->mode_ext, s->bit_rate, s->sample_rate,
                             s->lsf, &next, &covered, &bands, &bound))
        return AVERROR_INVALIDDATA;
    skip_bits_long(&s->gb, next - start);
    int error = handle_crc(s, covered);
    if (error < 0)
        return error;
    if (!vive_mpa_layer_samples(s->gb.buffer, bytes, entries, sizeof(entries),
                                (const uint8_t *)scale_factor_mult, sizeof(scale_factor_mult),
                                (uint8_t *)s->sb_samples, sizeof(s->sb_samples),
                                next, limit, s->layer, s->nb_channels, bands, bound,
                                USE_FLOATS, HAVE_BIGENDIAN, &final, &frames))
        return AVERROR_INVALIDDATA;
    skip_bits_long(&s->gb, final - next);
    return frames;
}
