/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_CAMELLIA_LOCAL
#include VIVE_CAMELLIA_LOCAL
#else
#include "vive_camellia.h"
#endif
#include "overlap_view.h"

av_cold int av_camellia_init(AVCAMELLIA *ctx, const uint8_t *key, int bits)
{
    /* A rejected width may be passed with a null key. */
    size_t bytes = bits == 128 || bits == 192 || bits == 256 ? bits / 8 : 0;
    FFViveOverlapView v = ff_vive_overlap_view(key, bytes, (uint8_t *)ctx, sizeof(*ctx));
    return vive_av_camellia_schedule((uint8_t *)ctx, sizeof(*ctx), v.prefix, v.before, v.suffix,
                                    v.after, v.middle, v.shared, (unsigned)bits, HAVE_BIGENDIAN)
         ? 0 : AVERROR(EINVAL);
}

static void camellia_shared_block(const AVCAMELLIA *ctx, uint8_t *dst, const uint8_t *src,
                                  uint8_t *iv, int decrypt)
{
    uint8_t arena[sizeof(*ctx) + 3 * 16];
    FFViveBlockSpan places[4] = {{(const uint8_t *)ctx, sizeof(*ctx)}, {src, 16},
                                 {dst, 16}, {iv, iv ? 16 : 0}};
    size_t size = ff_vive_place_block(places);
    memcpy(arena + places[0].at, ctx, sizeof(*ctx));
    memcpy(arena + places[1].at, src, 16);
    if (iv)
        memcpy(arena + places[3].at, iv, 16);
    vive_av_camellia_blocks(arena, size, NULL, 0, NULL, 0, NULL, 0, NULL, 0,
                            places[1].at, 16, places[2].at, places[0].at, places[3].at,
                            1, 1, iv != NULL, decrypt != 0, HAVE_BIGENDIAN);
    memcpy(dst, arena + places[2].at, 16);
    if (iv)
        memcpy(iv, arena + places[3].at, 16);
}

void av_camellia_crypt(AVCAMELLIA *ctx, uint8_t *dst, const uint8_t *src, int count,
                       uint8_t *iv, int decrypt)
{
    if (!count)
        return;
    size_t size = (size_t)count * 16, chain = iv ? 16 : 0;
    const uint8_t *keys = (const uint8_t *)ctx;
    if (ff_vive_overlap_view(keys, sizeof(*ctx), dst, size).shared ||
        ff_vive_overlap_view(keys, sizeof(*ctx), iv, chain).shared ||
        ff_vive_overlap_view(src, size, iv, chain).shared ||
        ff_vive_overlap_view(iv, chain, dst, size).shared) {
        for (int i = 0; i < count; i++)
            camellia_shared_block(ctx, dst + (size_t)i * 16, src + (size_t)i * 16, iv, decrypt);
    } else {
        FFViveOverlapView v = ff_vive_overlap_view(src, size, dst, size);
        vive_av_camellia_blocks(dst, size, iv, chain, keys, sizeof(*ctx), v.prefix, v.before,
                                v.suffix, v.after, v.middle, v.shared, 0, 0, 0, 0, count,
                                iv != NULL, decrypt != 0, HAVE_BIGENDIAN);
    }
}
