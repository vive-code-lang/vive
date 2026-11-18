/* SPDX-License-Identifier: LGPL-2.1-or-later
 * HTTP authentication, originally copyright (c) 2010 Martin Storsjo. */
#include <vive_url_http.h>
#include "libavutil/bprint.h"

typedef struct HttpChallenge {
    HTTPAuthState *state;
    const char *value;
    unsigned mode;
} HttpChallenge;

static void http_challenge_field(void *ref, const char *key, int n, char **dest, int *capacity)
{
    HttpChallenge *j = ref;
    DigestParams *d = &j->state->digest_params;
    uint64_t id;
    if (!vive_url_http_auth_attr(j->mode, (const uint8_t *)key, n, &id) || !id) return;
    char *fields[] = {NULL, j->state->realm, d->nonce, d->opaque, d->algorithm, d->qop, d->stale};
    const int sizes[] = {0, sizeof(j->state->realm), sizeof(d->nonce), sizeof(d->opaque), sizeof(d->algorithm), sizeof(d->qop), sizeof(d->stale)};
    *dest = fields[id]; *capacity = sizes[id];
}
bool ff_vive_http_auth_begin(uint64_t ref, uint64_t type)
{
    HTTPAuthState *s = ((HttpChallenge *)(uintptr_t)ref)->state;
    s->auth_type = type;
    s->realm[0] = 0;
    s->stale = 0;
    if (type == HTTP_AUTH_DIGEST) memset(&s->digest_params, 0, sizeof(s->digest_params));
    return true;
}
bool ff_vive_http_auth_params(uint64_t ref, uint64_t mode, uint64_t offset)
{
    HttpChallenge *j = (HttpChallenge *)(uintptr_t)ref;
    j->mode = mode;
    ff_parse_key_value(j->value + offset, http_challenge_field, j);
    return true;
}
bool ff_vive_http_auth_finish(uint64_t ref)
{
    HTTPAuthState *s = ((HttpChallenge *)(uintptr_t)ref)->state;
    DigestParams *d = &s->digest_params;
    uint64_t auth, stale;
    if (!vive_url_http_auth_flags((const uint8_t *)d->qop, strlen(d->qop), (const uint8_t *)d->stale, strlen(d->stale), &auth, &stale)) return false;
    av_strlcpy(d->qop, auth ? "auth" : "", sizeof(d->qop));
    s->stale = stale;
    return true;
}
void ff_http_auth_handle_header(HTTPAuthState *s, const char *key, const char *value)
{
    HttpChallenge j = {.state = s, .value = value};
    vive_url_http_auth_header((uintptr_t)&j, (const uint8_t *)key, strlen(key), (const uint8_t *)value, strlen(value), s->auth_type);
}

typedef struct HttpCredential {
    HTTPAuthState *state;
    const char *raw;
    char *decoded;
    const char *field[14];
    char cnonce[17], count[9], hash[3][33];
    struct AVMD5 *md5;
    AVBPrint out;
} HttpCredential;
bool ff_vive_http_auth_decode(uint64_t ref, uint64_t digest)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    if (!(j->decoded = ff_urldecode(j->raw, 0))) return false;
    if (digest) {
        char *colon = strchr(j->decoded, ':');
        if (!colon) return false;
        *colon = 0;
        j->field[0] = j->decoded;
        j->field[2] = colon + 1;
    }
    return true;
}
bool ff_vive_http_auth_base64(uint64_t ref)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    size_t n = strlen(j->decoded);
    size_t cap = AV_BASE64_SIZE(n);
    char *out = av_malloc(cap);
    if (!out) return false;
    char *ok = av_base64_encode(out, cap, (const uint8_t *)j->decoded, n);
    if (ok) av_bprint_append_data(&j->out, out, strlen(out));
    av_free(out);
    return ok != NULL;
}
bool ff_vive_http_auth_nonce(uint64_t ref)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    uint32_t words[2];
    j->state->digest_params.nc++;
    snprintf(j->count, sizeof(j->count), "%08x", j->state->digest_params.nc);
    for (int i = 0; i < 2; i++) words[i] = av_get_random_seed();
    ff_data_to_hex(j->cnonce, (const uint8_t *)words, sizeof(words), 1);
    return true;
}
bool ff_vive_http_auth_md5_new(uint64_t ref)
{
    return (((HttpCredential *)(uintptr_t)ref)->md5 = av_md5_alloc()) != NULL;
}
bool ff_vive_http_auth_md5_start(uint64_t ref)
{
    av_md5_init(((HttpCredential *)(uintptr_t)ref)->md5);
    return true;
}
bool ff_vive_http_auth_md5_field(uint64_t ref, uint64_t id)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    av_md5_update(j->md5, (const uint8_t *)j->field[id], strlen(j->field[id]));
    return true;
}
bool ff_vive_http_auth_md5_colon(uint64_t ref)
{
    av_md5_update(((HttpCredential *)(uintptr_t)ref)->md5, (const uint8_t *)":", 1);
    return true;
}
bool ff_vive_http_auth_md5_end(uint64_t ref, uint64_t id)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    uint8_t digest[16];
    av_md5_final(j->md5, digest);
    ff_data_to_hex(j->hash[id-11], digest, sizeof(digest), 1);
    return true;
}
bool ff_vive_http_auth_text(uint64_t ref, const uint8_t *p, size_t n)
{
    av_bprint_append_data(&((HttpCredential *)(uintptr_t)ref)->out, (const char *)p, n);
    return true;
}
bool ff_vive_http_auth_field(uint64_t ref, uint64_t id)
{
    HttpCredential *j = (HttpCredential *)(uintptr_t)ref;
    av_bprint_append_data(&j->out, j->field[id], strlen(j->field[id]));
    return true;
}
char *ff_http_auth_create_response(HTTPAuthState *s, const char *auth, const char *uri, const char *method)
{
    DigestParams *d = &s->digest_params;
    HttpCredential j = {.state = s, .raw = auth};
    const char *fields[] = {NULL, s->realm, NULL, d->nonce, j.cnonce, j.count, method, uri, d->algorithm, d->opaque, d->qop, j.hash[0], j.hash[1], j.hash[2]};
    char *result = NULL;
    uint64_t present;
    memcpy(j.field, fields, sizeof(fields));
    av_bprint_init(&j.out, 0, AV_BPRINT_SIZE_UNLIMITED);
    s->stale = 0;
    bool ok = vive_url_http_auth_response((uintptr_t)&j, (const uint8_t *)auth, auth ? strlen(auth) : 0,
                                          (const uint8_t *)d->algorithm, strlen(d->algorithm), (const uint8_t *)d->qop,
                                          strlen(d->qop), s->auth_type, d->opaque[0] != 0, &present);
    av_bprint_finalize(&j.out, ok && present && av_bprint_is_complete(&j.out) ? &result : NULL);
    av_free(j.md5); av_free(j.decoded);
    return result;
}
