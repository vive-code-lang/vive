/* SPDX-License-Identifier: LGPL-2.1-or-later
 * TAK header projection for FFmpeg, copyright 2012 Paul B Mahol. */
#include "tak_common.h"

bool ff_vive_tak_checksum24(const uint8_t *src, size_t size, uint64_t *value)
{
    *value = av_crc(av_crc_get_table(AV_CRC_24_IEEE), 0xce04b7, src, size);
    return true;
}

int ff_tak_check_crc(const uint8_t *src, unsigned int size)
{
    uint64_t valid;
    return vive_tak_crc(src, size, &valid) && valid ? 0 : AVERROR_INVALIDDATA;
}

static int tak_parse_checked(GetBitContext *gb, TAKStreamInfo *ti, FFViveTAKHeader *parse)
{
    uint8_t state[24] = { 0 }, fields[52];
    uint64_t effects, reason;
    size_t bytes = ((uint64_t)gb->size_in_bits + 7) / 8;
    AV_WL32(state + 16, gb->size_in_bits);
    state[20] = CACHED_BITSTREAM_READER | (UNCHECKED_BITSTREAM_READER << 1) | (!HAVE_FAST_64BIT << 2);
#if CACHED_BITSTREAM_READER
    AV_WL64(state, gb->bits);
    AV_WL32(state + 8, gb->ptr - gb->buffer);
    AV_WL32(state + 12, gb->bits_valid);
#else
    AV_WL32(state + 8, gb->index);
#endif
    if (!parse(gb->buffer, bytes + AV_INPUT_BUFFER_PADDING_SIZE, state, sizeof(state),
               fields, sizeof(fields), &effects, &reason))
        return 2;
#if CACHED_BITSTREAM_READER
    gb->bits = AV_RL64(state);
    gb->ptr = gb->buffer + AV_RL32(state + 8);
    gb->bits_valid = AV_RL32(state + 12);
#else
    gb->index = AV_RL32(state + 8);
#endif
    if (effects & 1) {
        ti->flags = AV_RL32(fields);
        ti->frame_num = AV_RL32(fields + 4);
        ti->last_frame_samples = AV_RL32(fields + 8);
    }
    if (effects & 2) {
        ti->codec = AV_RL32(fields + 12);
        ti->data_type = AV_RL32(fields + 16);
        ti->sample_rate = AV_RL32(fields + 20);
        ti->bps = AV_RL32(fields + 24);
        ti->channels = AV_RL32(fields + 28);
        ti->samples = AV_RL64(fields + 32);
        ti->ch_layout = AV_RL64(fields + 40);
    }
    if (effects & 4)
        ti->frame_samples = AV_RL32(fields + 48);
    return reason;
}

int avpriv_tak_parse_streaminfo(TAKStreamInfo *ti, const uint8_t *bytes, int len)
{
    GetBitContext gb;
    if (init_get_bits8(&gb, bytes, len) < 0)
        return AVERROR_INVALIDDATA;
    return tak_parse_checked(&gb, ti, vive_tak_streaminfo) ? AVERROR_INVALIDDATA : 0;
}

int ff_tak_decode_frame_header(void *log, GetBitContext *gb, TAKStreamInfo *ti, int offset)
{
    int reason = tak_parse_checked(gb, ti, vive_tak_frame_header);
    if (reason == 1)
        av_log(log, AV_LOG_ERROR + offset, "missing sync id\n");
    return reason ? AVERROR_INVALIDDATA : 0;
}
