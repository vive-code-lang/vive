/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_usac.h>

static int decode_spectrum_ac(AACDecContext *s, float coef[1024], GetBitContext *gb,
                              AACArithState *state, int reset, uint16_t len, uint16_t n)
{
    uint64_t next, context, reason;
    int start = get_bits_count(gb);
    if (!vive_usac_spectral(VIVE_USAC_BITS(gb),
                            (const uint8_t *)ff_aac_ac_hash_m, sizeof(ff_aac_ac_hash_m),
                            ff_aac_ac_lookup_m, sizeof(ff_aac_ac_lookup_m),
                            (const uint8_t *)ff_aac_ac_msb_cdfs, sizeof(ff_aac_ac_msb_cdfs),
                            (const uint8_t *)ff_aac_ac_lsb_cdfs, sizeof(ff_aac_ac_lsb_cdfs),
                            (uint8_t *)coef, n * sizeof(*coef), state->last, sizeof(state->last),
                            state->cur, sizeof(state->cur), start, VIVE_USAC_CAP(gb), HAVE_BIGENDIAN,
                            state->last_len, n, len, reset, &next, &context, &reason))
        return AVERROR_INVALIDDATA;
    state->state_pre = context;
    state->last_len = n;
    skip_bits_long(gb, (int)next - start);
    return reason ? AVERROR(EINVAL) : 0;
}
