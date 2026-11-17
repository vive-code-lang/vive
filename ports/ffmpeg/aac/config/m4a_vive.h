/* SPDX-License-Identifier: LGPL-2.1-or-later */
int ff_mpeg4audio_get_config_gb(MPEG4AudioConfig *c, GetBitContext *gb,
                                int sync_extension, void *logctx)
{
    uint8_t fields[11 * 4];
    int start = get_bits_count(gb);
    uint64_t cursor, specific, reason, written;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
    size_t size = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;

    if (!vive_m4a_config(gb->buffer, size, ff_mpeg4audio_channels, sizeof(ff_mpeg4audio_channels),
                         start, gb->size_in_bits, cap, sync_extension, fields, sizeof(fields),
                         &cursor, &specific, &reason, &written))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)cursor - start);

#define ASSIGN(i, field) if (written & (1u << (i))) c->field = (int32_t)AV_RL32(fields + (i) * 4)
    ASSIGN(0, object_type);
    ASSIGN(1, sampling_index);
    ASSIGN(2, sample_rate);
    ASSIGN(3, chan_config);
    ASSIGN(4, sbr);
    ASSIGN(5, ext_object_type);
    ASSIGN(6, ext_sampling_index);
    ASSIGN(7, ext_sample_rate);
    ASSIGN(8, ext_chan_config);
    ASSIGN(9, channels);
    ASSIGN(10, ps);
#undef ASSIGN

    if (reason == 2)
        av_log(logctx, AV_LOG_ERROR, "Invalid chan_config %d\n", c->chan_config);
    if (reason == 3)
        av_log(logctx, AV_LOG_ERROR, "Invalid sample rate %d\n", c->sample_rate);
    return reason ? AVERROR_INVALIDDATA : (int)specific;
}
