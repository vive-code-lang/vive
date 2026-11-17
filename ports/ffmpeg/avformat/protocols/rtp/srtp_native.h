/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtp.h>

typedef struct ViveSRTP {
    SRTPContext *s;
    const char *suite, *params;
    int *length;
} ViveSRTP;
#define SRTP_JOB(ref) ((ViveSRTP *)(uintptr_t)(ref))

bool ff_vive_srtp_release(uint64_t ref)
{
    ff_srtp_free(SRTP_JOB(ref)->s);
    return true;
}
bool ff_vive_srtp_tags(uint64_t ref, uint64_t media, uint64_t control)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    s->rtp_hmac_size = media;
    s->rtcp_hmac_size = control;
    return true;
}
bool ff_vive_srtp_decode_key(uint64_t ref, uint8_t *material, size_t size, uint64_t *decoded)
{
    *decoded = av_base64_decode(material, SRTP_JOB(ref)->params, size);
    return true;
}
bool ff_vive_srtp_start_key(uint64_t ref, const uint8_t *material, size_t size, uint64_t *status)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    s->aes = av_aes_alloc();
    s->hmac = av_hmac_alloc(AV_HMAC_SHA1);
    *status = AVERROR(ENOMEM);
    if (!s->aes || !s->hmac)
        return true;
    memcpy(s->master_key, material, sizeof(s->master_key));
    memcpy(s->master_salt, material + sizeof(s->master_key), sizeof(s->master_salt));
    *status = av_aes_init(s->aes, s->master_key, 128, 0);
    return true;
}
bool ff_vive_srtp_save_key(uint64_t ref, uint64_t label, const uint8_t *src, size_t size)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    uint8_t *keys[] = { s->rtp_key, s->rtp_auth, s->rtp_salt,
                        s->rtcp_key, s->rtcp_auth, s->rtcp_salt };
    memcpy(keys[label], src, size);
    return true;
}
bool ff_vive_srtp_block(uint64_t ref, const uint8_t *iv, size_t iv_size, uint8_t *stream, size_t stream_size)
{
    av_aes_crypt(SRTP_JOB(ref)->s->aes, stream, iv, 1, NULL, 0);
    return true;
}
bool ff_vive_srtp_report(uint64_t ref, uint64_t which)
{
    switch (which) {
    case 0: av_log(NULL, AV_LOG_WARNING, "SRTP Crypto suite %s not supported\n", SRTP_JOB(ref)->suite); break;
    case 1: av_log(NULL, AV_LOG_WARNING, "Incorrect amount of SRTP params\n"); break;
    case 2: av_log(NULL, AV_LOG_WARNING, "HMAC mismatch\n"); break;
    }
    return true;
}
bool ff_vive_srtp_packet_key(uint64_t ref, uint64_t control, uint8_t *iv, size_t size)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    memcpy(iv, control ? s->rtcp_salt : s->rtp_salt, sizeof(s->rtp_salt));
    av_aes_init(s->aes, control ? s->rtcp_key : s->rtp_key, 128, 0);
    return true;
}
bool ff_vive_srtp_authenticate(uint64_t ref, uint64_t control, const uint8_t *src, size_t size)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    av_hmac_init(s->hmac, control ? s->rtcp_auth : s->rtp_auth, sizeof(s->rtp_auth));
    av_hmac_update(s->hmac, src, size);
    return true;
}
bool ff_vive_srtp_auth_more(uint64_t ref, const uint8_t *src, size_t size)
{
    av_hmac_update(SRTP_JOB(ref)->s->hmac, src, size);
    return true;
}
bool ff_vive_srtp_auth_tag(uint64_t ref, uint8_t *digest, size_t size)
{
    av_hmac_final(SRTP_JOB(ref)->s->hmac, digest, size);
    return true;
}
bool ff_vive_srtp_state(uint64_t ref, uint64_t *initialized, uint64_t *largest, uint64_t *roc, uint64_t *rtcp)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    *initialized = s->seq_initialized;
    *largest = s->seq_largest;
    *roc = s->roc;
    *rtcp = s->rtcp_index;
    return true;
}
bool ff_vive_srtp_media(uint64_t ref, uint64_t initialized, uint64_t largest, uint64_t roc)
{
    SRTPContext *s = SRTP_JOB(ref)->s;
    s->seq_initialized = initialized;
    s->seq_largest = largest;
    s->roc = roc;
    return true;
}
bool ff_vive_srtp_control(uint64_t ref, uint64_t next)
{
    SRTP_JOB(ref)->s->rtcp_index = next;
    return true;
}
bool ff_vive_srtp_length(uint64_t ref, uint64_t size)
{
    *SRTP_JOB(ref)->length = size;
    return true;
}

int ff_srtp_set_crypto(SRTPContext *s, const char *suite, const char *params)
{
    ViveSRTP q = { .s = s, .suite = suite, .params = params };
    uint8_t material[30], iv[16], stream[16], result[20];
    uint64_t status;
    return vive_srtp_set_crypto((uintptr_t)&q, (const uint8_t *)suite, strlen(suite),
        material, sizeof(material), iv, sizeof(iv), stream, sizeof(stream), result, sizeof(result),
        AVERROR(EINVAL), &status) ? (int)status : AVERROR_BUG;
}
int ff_srtp_encrypt(SRTPContext *s, const uint8_t *in, int len, uint8_t *out, int outlen)
{
    ViveSRTP q = { .s = s };
    uint8_t iv[16], stream[16], digest[20];
    uint64_t capacity, status;
    if (!vive_srtp_output_size(in, FFMAX(len, 0), FFMAX(outlen, 0), s->rtp_hmac_size,
                              s->rtcp_hmac_size, AVERROR_INVALIDDATA, &capacity))
        return AVERROR_BUG;
    if ((int64_t)capacity <= 0)
        return capacity;
    memmove(out, in, len);
    return vive_srtp_seal((uintptr_t)&q, out, capacity, iv, sizeof(iv), stream, sizeof(stream),
        digest, sizeof(digest), len, s->rtp_hmac_size, s->rtcp_hmac_size, AVERROR_INVALIDDATA,
        &status) ? (int)status : AVERROR_BUG;
}
int ff_srtp_decrypt(SRTPContext *s, uint8_t *buf, int *length)
{
    ViveSRTP q = { .s = s, .length = length };
    uint8_t iv[16], stream[16], digest[20];
    uint64_t status;
    return vive_srtp_open_packet((uintptr_t)&q, buf, FFMAX(*length, 0), iv, sizeof(iv), stream,
        sizeof(stream), digest, sizeof(digest), FFMAX(*length, 0), s->rtp_hmac_size, s->rtcp_hmac_size,
        AVERROR_INVALIDDATA, &status) ? (int)status : AVERROR_BUG;
}
