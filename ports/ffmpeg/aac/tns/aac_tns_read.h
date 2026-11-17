/* SPDX-License-Identifier: LGPL-2.1-or-later */
int ff_aac_decode_tns(AACDecContext *ac, TemporalNoiseShaping *tns, GetBitContext *gb,
                      const IndividualChannelStream *ics)
{
    uint64_t cursor, invalid, maximum;
    int start = get_bits_count(gb);
    int aot = ac->oc[1].m4ac.object_type;
    uint64_t cap = UNCHECKED_BITSTREAM_READER ? UINT64_MAX : gb->size_in_bits_plus8;
    size_t bytes = (gb->size_in_bits + 7) / 8 + AV_INPUT_BUFFER_PADDING_SIZE;
#define TNS_FIELD(x) (uint8_t *)tns->x, sizeof(tns->x)
#define TNS_TABLE(i,n) (const uint8_t *)ff_tns_tmp2_map[i], (n) * sizeof(float)
    if (!vive_aac_tns_read(gb->buffer, bytes, start, cap, ics->num_windows,
                           ics->window_sequence[0] == EIGHT_SHORT_SEQUENCE,
                           aot == AOT_USAC, aot == AOT_AAC_MAIN,
                           CONFIG_AAC_FIXED_DECODER && ac->is_fixed, HAVE_BIGENDIAN,
                           TNS_FIELD(n_filt), TNS_FIELD(length), TNS_FIELD(order), TNS_FIELD(direction),
                           TNS_FIELD(coef), TNS_TABLE(0,8), TNS_TABLE(1,16), TNS_TABLE(2,4), TNS_TABLE(3,8),
                           &cursor, &invalid, &maximum))
        return AVERROR_INVALIDDATA;
#undef TNS_FIELD
#undef TNS_TABLE
    skip_bits_long(gb, (int)cursor - start);
    if (invalid) {
        av_log(ac->avctx, AV_LOG_ERROR, "TNS filter order %d is greater than maximum %d.\n",
               (int)invalid, (int)maximum);
        return AVERROR_INVALIDDATA;
    }
    return 0;
}
