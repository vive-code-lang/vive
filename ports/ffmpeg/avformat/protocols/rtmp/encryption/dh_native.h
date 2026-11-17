/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtmpe.h>
#define DH_CTX(ref) ((FF_DH *)(uintptr_t)(ref))
#define DH_BN(ref) ((FFBigNum)(uintptr_t)(ref))

static FFBigNum *dh_slot(FF_DH *dh, unsigned role)
{
    FFBigNum *slots[] = { &dh->p, &dh->g, &dh->pub_key, &dh->priv_key };
    return slots[role];
}
bool ff_vive_dh_new(uint64_t bits, uint64_t *ctx)
{
    FF_DH *dh = dh_new();
    if (dh) dh->length = (long)bits;
    *ctx = (uintptr_t)dh;
    return true;
}
bool ff_vive_dh_free(uint64_t ctx)
{
    av_free(DH_CTX(ctx));
    return true;
}
bool ff_vive_dh_get(uint64_t ctx, uint64_t role, uint64_t *value)
{
    *value = (uintptr_t)*dh_slot(DH_CTX(ctx), role);
    return true;
}
bool ff_vive_dh_set(uint64_t ctx, uint64_t role, uint64_t value)
{
    *dh_slot(DH_CTX(ctx), role) = DH_BN(value);
    return true;
}
bool ff_vive_dh_bn_new(uint64_t *value)
{
    FFBigNum n = NULL;
    bn_new(n);
    *value = (uintptr_t)n;
    return true;
}
bool ff_vive_dh_bn_free(uint64_t value)
{
    FFBigNum n = DH_BN(value);
    if (n) { bn_free(n); }
    return true;
}
bool ff_vive_dh_group(uint64_t kind, uint64_t *value)
{
    FFBigNum n = NULL;
    int ok;
    bn_hex2bn(n, kind ? Q1024 : P1024, ok);
    if (!ok && n) { bn_free(n); n = NULL; }
    *value = (uintptr_t)n;
    return true;
}
bool ff_vive_dh_word(uint64_t value, uint64_t word)
{
    bn_set_word(DH_BN(value), word);
    return true;
}
bool ff_vive_dh_size(uint64_t value, uint64_t *bytes)
{
    *bytes = bn_num_bytes(DH_BN(value));
    return true;
}
bool ff_vive_dh_random(uint64_t value, uint64_t bits)
{
    int width = bits;
    bn_random(DH_BN(value), width);
    return true;
}
bool ff_vive_dh_compare(uint64_t a, uint64_t b, uint64_t *order)
{
    *order = bn_cmp(DH_BN(a), DH_BN(b));
    return true;
}
bool ff_vive_dh_one(uint64_t value, uint64_t *yes)
{
    *yes = !bn_cmp_1(DH_BN(value));
    return true;
}
bool ff_vive_dh_copy(uint64_t target, uint64_t original)
{
    bn_copy(DH_BN(target), DH_BN(original));
    return true;
}
bool ff_vive_dh_decrement(uint64_t value)
{
    bn_sub_word(DH_BN(value), 1);
    return true;
}
bool ff_vive_dh_pow(uint64_t dst, uint64_t base, uint64_t exponent, uint64_t modulus, uint64_t *status)
{
    *status = bn_modexp(DH_BN(dst), DH_BN(base), DH_BN(exponent), DH_BN(modulus));
    return true;
}
bool ff_vive_dh_import(const uint8_t *src, size_t size, uint64_t *value)
{
    FFBigNum n = NULL;
    bn_bin2bn(n, src, size);
    *value = (uintptr_t)n;
    return true;
}
bool ff_vive_dh_export(uint64_t value, uint8_t *dst, size_t size)
{
    bn_bn2bin(DH_BN(value), dst, size);
    return true;
}
av_cold FF_DH *ff_dh_init(int bits)
{
    uint64_t dh = 0;
    return vive_rtmp_dh_init(bits, &dh) ? DH_CTX(dh) : NULL;
}
void ff_dh_free(FF_DH *dh)
{
    vive_rtmp_dh_release((uintptr_t)dh);
}
int ff_dh_generate_public_key(FF_DH *dh)
{
    uint64_t status;
    return vive_rtmp_dh_generate((uintptr_t)dh, AVERROR(EINVAL), AVERROR(ENOMEM),
                                 &status) ? (int)status : AVERROR_BUG;
}
int ff_dh_write_public_key(FF_DH *dh, uint8_t *out, int len)
{
    uint64_t status;
    return vive_rtmp_dh_public((uintptr_t)dh, out, FFMAX(len, 0), AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}
int ff_dh_compute_shared_secret_key(FF_DH *dh, const uint8_t *pub, int n, uint8_t *out, int len)
{
    uint64_t status;
    return vive_rtmp_dh_shared((uintptr_t)dh, pub, n, out, FFMAX(len, 0), AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)status : AVERROR_BUG;
}
