/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "hmac_abi.h"
#include "hash_abi.h"

#define MAX_HASHLEN 64
#define MAX_BLOCKLEN 128

struct AVHMAC {
    uint64_t family, state;
    int hashlen;
    uint8_t outer[MAX_BLOCKLEN];
};

bool ff_vive_hmac_record_new(uint64_t *record)
{
    return ff_vive_digest_record_alloc(sizeof(AVHMAC), record);
}

bool ff_vive_hmac_record_bind(uint64_t record, uint64_t family, uint64_t width, uint64_t state)
{
    AVHMAC *c = (void *)(uintptr_t)record;
    c->family = family;
    c->state = state;
    c->hashlen = width;
    return true;
}

AVHMAC *av_hmac_alloc(enum AVHMACType type)
{
    uint64_t record;
    return vive_hmac_open(type, &record) ? (AVHMAC *)(uintptr_t)record : NULL;
}

void av_hmac_free(AVHMAC *c)
{
    if (c)
        av_assert0(vive_hash_drop((uintptr_t)c, c->family, c->state));
}

void av_hmac_init(AVHMAC *c, const uint8_t *key, unsigned keylen)
{
    uint8_t inner[sizeof(c->outer)];
    av_assert0(vive_hmac_init(c->family, c->state, c->hashlen, key, keylen,
                               c->outer, sizeof(c->outer), inner, sizeof(inner)));
}

void av_hmac_update(AVHMAC *c, const uint8_t *data, unsigned len)
{
    uint64_t ignored;
    av_assert0(vive_digest_feed(c->family, c->state, 0, data, len, &ignored));
}

int av_hmac_final(AVHMAC *c, uint8_t *out, unsigned outlen)
{
    uint64_t written;
    if (!vive_hmac_final(c->family, c->state, c->hashlen, c->outer, sizeof(c->outer),
                         out, outlen, &written))
        return AVERROR(EINVAL);
    return written;
}

int av_hmac_calc(AVHMAC *c, const uint8_t *data, unsigned len,
                 const uint8_t *key, unsigned keylen, uint8_t *out, unsigned outlen)
{
    av_hmac_init(c, key, keylen);
    av_hmac_update(c, data, len);
    return av_hmac_final(c, out, outlen);
}
