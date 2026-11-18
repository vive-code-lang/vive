/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_des.h>
#include "overlap_view.h"

int av_des_init(AVDES *d, const uint8_t *key, int key_bits, av_unused int decrypt)
{
    uint64_t size;
    if (!vive_av_des_key_bytes(key_bits, &size) || !size)
        return AVERROR(EINVAL);
    FFViveOverlapView k = ff_vive_overlap_view(key, size, (uint8_t *)d, sizeof(*d));
    return vive_av_des_key((uint8_t *)d, sizeof(*d), k.prefix, k.before, k.suffix, k.after,
                           k.middle, k.shared, size, offsetof(AVDES, triple_des), HAVE_BIGENDIAN)
         ? 0 : AVERROR_BUG;
}

static void av_des_crypt_mac(AVDES *d, uint8_t *dst, const uint8_t *src,
                             int count, uint8_t *iv, int decrypt, int mac)
{
    if (count <= 0)
        return;
    size_t len = (size_t)count * 8;
    size_t size = mac ? 8 : len;
    FFViveOverlapView k = ff_vive_overlap_view((const uint8_t *)d, sizeof(*d), dst, size);
    FFViveOverlapView s = ff_vive_overlap_view(src, src ? len : 0, dst, size);
    uint64_t last;
    if (vive_av_des_blocks(dst, size, k.prefix, k.before, k.suffix, k.after,
                           s.prefix, s.before, s.suffix, s.after,
                           k.middle, k.shared, s.middle, s.shared,
                           offsetof(AVDES, triple_des), HAVE_BIGENDIAN, count,
                           src != NULL, iv != NULL, decrypt != 0, mac,
                           iv ? AV_RB64(iv) : 0, &last) && iv)
        AV_WB64(iv, last);
}
