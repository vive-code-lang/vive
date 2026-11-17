/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifdef VIVE_BLOWFISH_LOCAL
#include VIVE_BLOWFISH_LOCAL
#else
#include "vive_blowfish.h"
#endif
#include "overlap_view.h"

av_cold void av_blowfish_init(AVBlowfish *ctx, const uint8_t *key, int key_len)
{
    /* Only 18 four-byte words consume the key. A nonpositive length in the
     * original resets the index after every read of key[0]. */
    size_t size = av_clip(key_len, 1, 4 * (AV_BF_ROUNDS + 2));
    uint8_t *state = (uint8_t *)ctx;
    FFViveOverlapView v = ff_vive_overlap_view(key, size, state, sizeof(*ctx));
    vive_av_blowfish_key(state, sizeof(*ctx), v.prefix, v.before, v.suffix, v.after,
                         v.middle, v.shared, HAVE_BIGENDIAN);
}

void av_blowfish_crypt_ecb(AVBlowfish *ctx, uint32_t *xl, uint32_t *xr, int decrypt)
{
    uint64_t left = *xl, right = *xr;
    vive_av_blowfish_rounds((uint8_t *)ctx, sizeof(*ctx), 0, left, right, !!decrypt,
                            HAVE_BIGENDIAN, &left, &right);
    *xl = (uint32_t)left;
    *xr = (uint32_t)right;
}

static void ff_blowfish_alias_block(AVBlowfish *ctx, uint8_t *dst, const uint8_t *src,
                                    uint8_t *iv, int decrypt)
{
    uint8_t arena[sizeof(*ctx) + 24];
    FFViveBlockSpan s[] = { { (uint8_t *)ctx, sizeof(*ctx), 0 }, { src, 8, 0 },
                           { dst, 8, 0 }, { iv, iv ? 8 : 0, 0 } };
    size_t size = ff_vive_place_block(s);
    memcpy(arena + s[0].at, ctx, sizeof(*ctx));
    memcpy(arena + s[1].at, src, 8);
    if (iv)
        memcpy(arena + s[3].at, iv, 8);
    vive_av_blowfish_blocks(NULL, 0, arena, size, NULL, 0, NULL, 0, NULL, 0,
                            s[1].at, 8, s[2].at, s[0].at, s[3].at, 1, 1,
                            iv != NULL, !!decrypt, HAVE_BIGENDIAN);
    memcpy(dst, arena + s[2].at, 8);
    if (iv)
        memcpy(iv, arena + s[3].at, 8);
}

void av_blowfish_crypt(AVBlowfish *ctx, uint8_t *dst, const uint8_t *src,
                       int count, uint8_t *iv, int decrypt)
{
    const size_t bytes = (size_t)count * 8, chain = iv ? 8 : 0;
    uint8_t *state = (uint8_t *)ctx;
    if (!count)
        return;
    if (ff_vive_overlap_view(state, sizeof(*ctx), dst, bytes).shared ||
        ff_vive_overlap_view(state, sizeof(*ctx), iv, chain).shared ||
        ff_vive_overlap_view(src, bytes, iv, chain).shared ||
        ff_vive_overlap_view(iv, chain, dst, bytes).shared ||
        ff_vive_overlap_view(src, bytes, state, sizeof(*ctx)).shared) {
        for (int i = 0; i < count; i++, src += 8, dst += 8)
            ff_blowfish_alias_block(ctx, dst, src, iv, decrypt);
    } else {
        FFViveOverlapView v = ff_vive_overlap_view(src, bytes, dst, bytes);
        vive_av_blowfish_blocks(state, sizeof(*ctx), dst, bytes, iv, chain, v.prefix, v.before,
                                v.suffix, v.after, v.middle, v.shared, 0, 0, 0, 0, count,
                                iv != NULL, !!decrypt, HAVE_BIGENDIAN);
    }
}
