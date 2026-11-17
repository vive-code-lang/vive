/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_usac.h>

uint32_t ff_aac_ac_map_process(AACArithState *s, int reset, int n)
{
    uint64_t ctx;
    if (!vive_usac_ac_map(s->last, sizeof(s->last), s->cur, sizeof(s->cur), s->last_len, n, reset, &ctx))
        return 0;
    s->last_len = n;
    return s->state_pre = ctx;
}

uint32_t ff_aac_ac_get_context(AACArithState *s, uint32_t old, int i, int n)
{
    uint64_t ctx, next;
    if (!vive_usac_ac_context(s->last, sizeof(s->last), s->cur, sizeof(s->cur), s->state_pre, i, &ctx, &next))
        return 0;
    s->state_pre = next;
    return ctx;
}

uint32_t ff_aac_ac_get_pk(uint32_t c)
{
    uint64_t pk;
    if (!vive_usac_ac_model((const uint8_t *)ff_aac_ac_hash_m, sizeof(ff_aac_ac_hash_m),
                            ff_aac_ac_lookup_m, sizeof(ff_aac_ac_lookup_m), c, HAVE_BIGENDIAN, &pk))
        return 0;
    return pk;
}

void ff_aac_ac_update_context(AACArithState *s, int i, uint16_t a, uint16_t b)
{
    vive_usac_ac_update(s->last, sizeof(s->last), s->cur, sizeof(s->cur), i, a, b);
}

void ff_aac_ac_init(AACArith *ac, GetBitContext *gb)
{
    uint64_t value, next;
    int start = get_bits_count(gb);
    ac->low = 0;
    ac->high = UINT16_MAX;
    if (vive_usac_ac_init(VIVE_USAC_BITS(gb), start, VIVE_USAC_CAP(gb), &value, &next)) {
        ac->val = value;
        skip_bits_long(gb, (int)next - start);
    }
}

uint16_t ff_aac_ac_decode(AACArith *ac, GetBitContext *gb, const uint16_t *cdf, uint16_t n)
{
    uint64_t symbol, low, high, value, next;
    int start = get_bits_count(gb);
    if (!vive_usac_ac_decode(VIVE_USAC_BITS(gb), (const uint8_t *)cdf, n * sizeof(*cdf),
                             start, VIVE_USAC_CAP(gb), HAVE_BIGENDIAN, ac->low, ac->high, ac->val,
                             &symbol, &low, &high, &value, &next))
        return 0;
    ac->low = low;
    ac->high = high;
    ac->val = value;
    skip_bits_long(gb, (int)next - start);
    return symbol;
}

void ff_aac_ac_finish(AACArithState *s, int offset, int n)
{
    vive_usac_ac_finish(s->last, sizeof(s->last), offset, n);
}
