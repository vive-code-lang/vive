/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include <vive_rtmpe.h>
bool ff_vive_rtmpe_hmac_open(const uint8_t *key, size_t n, uint64_t *ctx)
{
    AVHMAC *hmac = av_hmac_alloc(AV_HMAC_SHA256);
    if (hmac) av_hmac_init(hmac, key, n);
    *ctx = (uintptr_t)hmac;
    return true;
}
bool ff_vive_rtmpe_hmac_feed(uint64_t ctx, const uint8_t *part, size_t n)
{
    av_hmac_update((AVHMAC *)(uintptr_t)ctx, part, n);
    return true;
}
bool ff_vive_rtmpe_hmac_close(uint64_t ctx, uint8_t *dst, size_t len)
{
    AVHMAC *hmac = (AVHMAC *)(uintptr_t)ctx;
    av_hmac_final(hmac, dst, len);
    av_hmac_free(hmac);
    return true;
}
int ff_rtmp_calc_digest(const uint8_t *src, int len, int gap, const uint8_t *key, int keylen, uint8_t *dst)
{
    uint64_t status;
    uint8_t digest[32];
    /* The handshake stores its signature inside the authenticated packet. */
    if (!vive_rtmp_digest(src, len, key, keylen, digest, sizeof(digest), gap, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    if ((int)status >= 0)
        memcpy(dst, digest, sizeof(digest));
    return (int)status;
}
int ff_rtmp_calc_digest_pos(const uint8_t *buf, int off, int mod_val, int add_val)
{
    uint64_t pos;
    return vive_rtmp_digest_pos(buf, off + 4, off, mod_val, add_val, &pos) ? (int)pos : AVERROR_BUG;
}
