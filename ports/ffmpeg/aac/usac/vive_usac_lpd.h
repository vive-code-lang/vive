/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_usac.h>

int ff_aac_parse_fac_data(AACUsacElemData *ce, GetBitContext *gb, int use_gain, int len)
{
    uint64_t gain, next, unsupported;
    int start = get_bits_count(gb);
    if (!vive_usac_lpd_fac(VIVE_USAC_BITS(gb), (uint8_t *)ce->fac.kv, sizeof(ce->fac.kv),
                           start, VIVE_USAC_CAP(gb), use_gain, len, ce->fac.gain, HAVE_BIGENDIAN,
                           &gain, &next, &unsupported))
        return AVERROR_INVALIDDATA;
    ce->fac.gain = gain;
    skip_bits_long(gb, (int)next - start);
    return unsupported ? AVERROR_PATCHWELCOME : 0;
}

int ff_aac_ldp_parse_channel_stream(AACDecContext *ac, AACUSACConfig *usac,
                                    AACUsacElemData *ce, GetBitContext *gb)
{
    uint64_t acelp, mode, bpf, previous, fac, last, length, next;
    int start = get_bits_count(gb);
    if (!vive_usac_lpd_header(VIVE_USAC_BITS(gb), start, VIVE_USAC_CAP(gb), usac->core_frame_len,
                              ce->ldp.last_lpd_mode, &acelp, &mode, &bpf, &previous,
                              &fac, &last, &length, &next))
        return AVERROR_INVALIDDATA;
    ce->ldp.acelp_core_mode = acelp;
    ce->ldp.lpd_mode = mode;
    ce->ldp.bpf_control_info = bpf;
    ce->ldp.core_mode_last = previous;
    ce->ldp.fac_data_present = fac;
    ce->ldp.last_lpd_mode = (int)last;
    skip_bits_long(gb, (int)next - start);
    return !previous && fac ? ff_aac_parse_fac_data(ce, gb, 1, length) : 0;
}
