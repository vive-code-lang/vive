/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_adts_header.h>

int ff_adts_header_parse(GetBitContext *gb, AACADTSHeaderInfo *h)
{
    int start = get_bits_count(gb);
    uint64_t stop, problem, crc, object, index, channels, frames, rate, samples, bitrate, length;
    size_t size = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)gb->size_in_bits_plus8;
    static const int errors[] = { 0, AAC_PARSE_ERROR_SYNC, AAC_PARSE_ERROR_SAMPLE_RATE, AAC_PARSE_ERROR_FRAME_SIZE };
    memset(h, 0, sizeof(*h));
    if (!vive_aac_adts_header(gb->buffer, size, start, cap, &stop, &problem, &crc, &object,
                              &index, &channels, &frames, &rate, &samples, &bitrate, &length))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)stop - start);
    if (problem)
        return errors[problem];
    h->crc_absent = crc;
    h->object_type = object;
    h->sampling_index = index;
    h->chan_config = channels;
    h->num_aac_frames = frames;
    h->sample_rate = rate;
    h->samples = samples;
    h->bit_rate = bitrate;
    h->frame_length = length;
    return length;
}
