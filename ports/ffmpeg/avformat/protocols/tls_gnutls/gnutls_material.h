/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_gnutls.h>
#include "libavutil/mem.h"

typedef struct GnuMaterial {
    gnutls_x509_privkey_t key;
    gnutls_x509_crt_t cert;
    const char *url[2];
    char *out[2];
    size_t capacity[2];
    AVBPrint input[2];
    char **fingerprint;
} GnuMaterial;

static GnuMaterial *gnu_material(uint64_t ref) { return (GnuMaterial *)(uintptr_t)ref; }

bool ff_vive_gnu_error(uint64_t kind, uint64_t *rc)
{
    static const int errors[] = { AVERROR(EIO), AVERROR(EINVAL), AVERROR(EAGAIN), AVERROR_EXIT, AVERROR_EOF };
    *rc = errors[kind];
    return true;
}

bool ff_vive_gnu_material_read(uint64_t ref, uint64_t kind, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    *rc = ff_url_read_all(m->url[kind], &m->input[kind]);
    return true;
}

bool ff_vive_gnu_new_item(uint64_t ref, uint64_t cert, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    *rc = cert ? gnutls_x509_crt_init(&m->cert) : gnutls_x509_privkey_init(&m->key);
    return true;
}

bool ff_vive_gnu_parse(uint64_t ref, uint64_t cert, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    gnutls_datum_t data = { (unsigned char *)m->input[cert].str, m->input[cert].len };
    *rc = cert ? gnutls_x509_crt_import(m->cert, &data, GNUTLS_X509_FMT_PEM)
               : gnutls_x509_privkey_import(m->key, &data, GNUTLS_X509_FMT_PEM);
    return true;
}

bool ff_vive_gnu_export(uint64_t ref, uint64_t cert, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    char *out = m->out[cert];
    size_t capacity = m->capacity[cert], size;
    if (!out || !capacity) { *rc = AVERROR(EINVAL); return true; }
    size = capacity - 1;
    int status = cert ? gnutls_x509_crt_export(m->cert, GNUTLS_X509_FMT_PEM, out, &size)
                      : gnutls_x509_privkey_export(m->key, GNUTLS_X509_FMT_PEM, out, &size);
    if (status < 0) {
        if (status == GNUTLS_E_SHORT_MEMORY_BUFFER)
            av_log(NULL, AV_LOG_ERROR, "TLS: Buffer size %zu is not enough to store %s PEM (need %zu)\n",
                   capacity, cert ? "certificate" : "private key", size + 1);
        *rc = AVERROR(EINVAL);
    } else {
        out[size] = 0;
        *rc = size;
    }
    return true;
}

bool ff_vive_gnu_private_generate(uint64_t ref, uint64_t *rc)
{
    *rc = gnutls_x509_privkey_generate(gnu_material(ref)->key, GNUTLS_PK_ECDSA,
            gnutls_sec_param_to_pk_bits(GNUTLS_PK_ECDSA, GNUTLS_SEC_PARAM_MEDIUM), 0);
    return true;
}

bool ff_vive_gnu_certificate_step(uint64_t ref, uint64_t step, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    uint8_t serial[8];
    switch (step) {
    case 0: *rc = gnutls_x509_crt_set_version(m->cert, 3); break;
    case 1:
        AV_WB64(serial, (uint64_t)av_get_random_seed());
        *rc = gnutls_x509_crt_set_serial(m->cert, serial, sizeof(serial));
        break;
    case 2: *rc = gnutls_x509_crt_set_activation_time(m->cert, time(NULL)); break;
    case 3: *rc = gnutls_x509_crt_set_expiration_time(m->cert, time(NULL) + 365 * 24 * 60 * 60); break;
    case 4: *rc = gnutls_x509_crt_set_dn(m->cert, "CN=lavf", NULL); break;
    case 5: *rc = gnutls_x509_crt_set_issuer_dn(m->cert, "CN=lavf", NULL); break;
    case 6: *rc = gnutls_x509_crt_set_key(m->cert, m->key); break;
    case 7: *rc = gnutls_x509_crt_sign2(m->cert, m->cert, m->key, GNUTLS_DIG_SHA256, 0); break;
    }
    return true;
}

bool ff_vive_gnu_fingerprint(uint64_t ref, uint64_t *rc)
{
    GnuMaterial *m = gnu_material(ref);
    unsigned char digest[MAX_MD_SIZE];
    size_t size = sizeof(digest);
    int status = gnutls_x509_crt_get_fingerprint(m->cert, GNUTLS_DIG_SHA256, digest, &size);
    if (status < 0) {
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to generate fingerprint, %s\n", gnutls_strerror(status));
        *rc = AVERROR(EINVAL);
    } else if (m->fingerprint) {
        uint64_t written;
        char *text = av_malloc(3 * size);
        if (!text) { *rc = AVERROR(ENOMEM); return true; }
        if (!vive_tls_fingerprint(digest, size, (uint8_t *)text, 3 * size, &written)) {
            av_free(text);
            return false;
        }
        *m->fingerprint = text;
        *rc = 0;
    } else {
        *rc = 0;
    }
    return true;
}

bool ff_vive_gnu_material_log(uint64_t ref, uint64_t event, uint64_t status)
{
    GnuMaterial *m = gnu_material(ref);
    static const char *const messages[] = {
        "open key file", "open certificate file", "init private key", "init certificate", "",
        "generate private key", "set certificate version", "set certificate serial",
        "set certificate activation time", "set certificate expiration time", "set certificate dn",
        "set certificate issuer dn", "set key", "sign certificate", "import private key", "import certificate"
    };
    if (event < 2) av_log(NULL, AV_LOG_ERROR, "TLS: Failed to %s %s\n", messages[event], m->url[event]);
    else if (event < 16) av_log(NULL, AV_LOG_ERROR, "TLS: Failed to %s: %s\n", messages[event], gnutls_strerror((int)status));
    else av_log(NULL, AV_LOG_ERROR, "TLS: Failed to %s %s to PEM string\n",
                m->url[0] ? "converter" : "convert", event == 16 ? "private key" : "certificate");
    return true;
}

bool ff_vive_gnu_material_release(uint64_t ref)
{
    GnuMaterial *m = gnu_material(ref);
    if (m->cert) gnutls_x509_crt_deinit(m->cert);
    if (m->key) gnutls_x509_privkey_deinit(m->key);
    m->cert = NULL;
    m->key = NULL;
    return true;
}

static int gnu_material_io(GnuMaterial *m, int generate)
{
    uint64_t rc;
    for (int i = 0; i < 2; i++) av_bprint_init(&m->input[i], 1, MAX_CERTIFICATE_SIZE);
    bool ok = vive_url_gnutls_materials((uintptr_t)m, generate, &rc);
    for (int i = 0; i < 2; i++) av_bprint_finalize(&m->input[i], NULL);
    return ok ? (int)rc : AVERROR_BUG;
}

int ff_ssl_read_key_cert(char *key_url, char *crt_url, char *key_buf, size_t key_sz,
                         char *crt_buf, size_t crt_sz, char **fingerprint)
{
    GnuMaterial m = { .url = { key_url, crt_url }, .out = { key_buf, crt_buf },
                      .capacity = { key_sz, crt_sz }, .fingerprint = fingerprint };
    return gnu_material_io(&m, 0);
}

int ff_ssl_gen_key_cert(char *key_buf, size_t key_sz, char *crt_buf, size_t crt_sz, char **fingerprint)
{
    GnuMaterial m = { .out = { key_buf, crt_buf }, .capacity = { key_sz, crt_sz }, .fingerprint = fingerprint };
    return gnu_material_io(&m, 1);
}
