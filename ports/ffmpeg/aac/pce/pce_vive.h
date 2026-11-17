/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int decode_pce(AVCodecContext *avctx, MPEG4AudioConfig *m4ac, uint8_t (*layout_map)[3],
                      GetBitContext *gb, int byte_align_ref)
{
    uint64_t cursor, tags, frequency, reason;
    int start = get_bits_count(gb);
    size_t bytes = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
    if (!vive_aac_pce_layout(gb->buffer, bytes, start, gb->size_in_bits, cap, byte_align_ref,
                             &layout_map[0][0], MAX_ELEM_ID * 4 * 3, &cursor, &tags, &frequency, &reason))
        return AVERROR_INVALIDDATA;
    skip_bits_long(gb, (int)cursor - start);
    if (m4ac->sampling_index != frequency)
        av_log(avctx, AV_LOG_WARNING, "Sample rate index in program config element does not "
                                      "match the sample rate index configured by the container.\n");
    if (reason) {
        av_log(avctx, AV_LOG_ERROR, "decode_pce: " overread_err);
        return reason == 1 ? -1 : AVERROR_INVALIDDATA;
    }
    return tags;
}
