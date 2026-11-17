/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_openssl.h>

typedef struct OSSLMaterial {
    const char *url[2];
    char *out[2], **fingerprint;
    size_t size[2];
    AVBPrint text[2];
    BIO *input[2], *output;
    EVP_PKEY *key;
    X509 *cert;
    X509_NAME *subject;
#if OPENSSL_VERSION_NUMBER < 0x30000000L
    EC_GROUP *group;
    EC_KEY *ec;
#endif
} OSSLMaterial;

static void ossl_material_release(OSSLMaterial *m)
{
    BIO_free(m->input[0]);
    BIO_free(m->input[1]);
    BIO_free(m->output);
    EVP_PKEY_free(m->key);
    X509_free(m->cert);
    X509_NAME_free(m->subject);
#if OPENSSL_VERSION_NUMBER < 0x30000000L
    EC_GROUP_free(m->group);
    EC_KEY_free(m->ec);
#endif
}

bool ff_vive_ossl_material_read(uint64_t ref, uint64_t field, uint64_t *status)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    *status = ff_url_read_all(m->url[field], &m->text[field]);
    return true;
}

bool ff_vive_ossl_memory_input(uint64_t ref, uint64_t field)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    m->input[field] = BIO_new_mem_buf(m->text[field].str, (int)m->text[field].len);
    return m->input[field] != NULL;
}

bool ff_vive_ossl_decode_input(uint64_t ref, uint64_t field)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    if (field) {
        m->cert = PEM_read_bio_X509(m->input[field], NULL, NULL, NULL);
        return m->cert != NULL;
    }
    m->key = PEM_read_bio_PrivateKey(m->input[field], NULL, NULL, NULL);
    return m->key != NULL;
}

bool ff_vive_ossl_pem_destination(uint64_t ref, uint64_t field, uint64_t *present, uint64_t *size)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    *present = m->out[field] != NULL;
    *size = m->size[field];
    return true;
}

bool ff_vive_ossl_memory_output(uint64_t ref)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    m->output = BIO_new(BIO_s_mem());
    return m->output != NULL;
}

bool ff_vive_ossl_write_pem(uint64_t ref, uint64_t field)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    return field ? PEM_write_bio_X509(m->output, m->cert) != 0
                 : PEM_write_bio_PrivateKey(m->output, m->key, NULL, NULL, 0, NULL, NULL) != 0;
}

bool ff_vive_ossl_copy_pem(uint64_t ref, uint64_t field, uint64_t limit, uint64_t *count)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    size_t read = 0;
    BIO_read_ex(m->output, m->out[field], limit, &read);
    *count = read;
    return true;
}

bool ff_vive_ossl_finish_pem(uint64_t ref, uint64_t field, uint64_t length)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    m->out[field][length] = 0;
    BIO_free(m->output);
    m->output = NULL;
    return true;
}

bool ff_vive_ossl_fingerprint(uint64_t ref, uint64_t *status)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    uint8_t digest[EVP_MAX_MD_SIZE], hex[3 * EVP_MAX_MD_SIZE];
    unsigned size = 0;
    uint64_t length;
    if (X509_digest(m->cert, EVP_sha256(), digest, &size) != 1) {
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to generate fingerprint, %s\n", ERR_error_string(ERR_get_error(), NULL));
        *status = AVERROR(EINVAL);
    } else if (!vive_url_ossl_fingerprint_text(digest, size, hex, sizeof(hex), &length)) {
        return false;
    } else {
        *status = m->fingerprint && !(*m->fingerprint = av_strndup((char *)hex, length)) ? AVERROR(ENOMEM) : 0;
    }
    return true;
}

bool ff_vive_ossl_key_step(uint64_t ref, uint64_t part)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
#if OPENSSL_VERSION_NUMBER < 0x30000000L
    switch (part) {
    case 1: return (m->key = EVP_PKEY_new()) != NULL;
    case 2: return (m->ec = EC_KEY_new()) != NULL;
    case 3: return (m->group = EC_GROUP_new_by_curve_name(NID_X9_62_prime256v1)) != NULL;
    case 4: return EC_KEY_set_group(m->ec, m->group) == 1;
    case 5: return EC_KEY_generate_key(m->ec) == 1;
    default: return EVP_PKEY_set1_EC_KEY(m->key, m->ec) == 1;
    }
#else
    m->key = EVP_EC_gen(SN_X9_62_prime256v1);
    return m->key != NULL;
#endif
}

bool ff_vive_ossl_cert_step(uint64_t ref, uint64_t part, uint64_t value)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    switch (part) {
    case 0: return (m->cert = X509_new()) != NULL;
    case 1: return (m->subject = X509_NAME_new()) != NULL;
    case 2: return ASN1_INTEGER_set_uint64(X509_get_serialNumber(m->cert), av_get_random_seed()) == 1;
    case 3: return X509_NAME_add_entry_by_txt(m->subject, "CN", MBSTRING_ASC, (const uint8_t *)"lavf", 4, -1, 0) == 1;
    case 4: return X509_set_issuer_name(m->cert, m->subject) == 1;
    case 5: return X509_set_subject_name(m->cert, m->subject) == 1;
    case 6: return X509_gmtime_adj(X509_get_notBefore(m->cert), value) != NULL;
    case 7: return X509_gmtime_adj(X509_get_notAfter(m->cert), value) != NULL;
    case 8: return X509_set_version(m->cert, value) == 1;
    case 9: return X509_set_pubkey(m->cert, m->key) == 1;
    default: return X509_sign(m->cert, m->key, EVP_sha256()) != 0;
    }
}

bool ff_vive_ossl_material_notice(uint64_t ref, uint64_t kind, uint64_t part)
{
    OSSLMaterial *m = (OSSLMaterial *)(uintptr_t)ref;
    if (kind == 0) {
#if OPENSSL_VERSION_NUMBER < 0x30000000L
        static const char *const actions[] = { "EC_KEY_set_group", "EC_KEY_generate_key", "EVP_PKEY_set1_EC_KEY" };
        if (part == 3) av_log(NULL, AV_LOG_ERROR, "TLS: Create EC group by curve=%d failed, %s",
                              NID_X9_62_prime256v1, ERR_error_string(ERR_get_error(), NULL));
        else av_log(NULL, AV_LOG_ERROR, "TLS: Generate private key, %s failed, %s\n",
                    actions[part - 4], ERR_error_string(ERR_get_error(), NULL));
#else
        av_log(NULL, AV_LOG_ERROR, "TLS: Generate private key, EVP_EC_gen curve=%s failed, %s\n",
               SN_X9_62_prime256v1, ERR_error_string(ERR_get_error(), NULL));
#endif
    } else if (kind == 1) {
        static const char *const event[] = { "set serial", "set CN", "set issuer", "set subject name", "set notBefore",
                                            "set notAfter", "set version", "set public key", "sign certificate" };
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to %s, %s\n", event[part - 2], ERR_error_string(ERR_get_error(), NULL));
    } else if (kind == 2) {
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to open %s file %s\n", part ? "cert" : "key", m->url[part]);
    } else if (kind == 3) {
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to generate fingerprint from %s\n", m->url[1]);
    } else {
        av_log(NULL, AV_LOG_ERROR, "TLS: Failed to read %s from %s\n", part ? "certificate" : "private key", m->url[part]);
    }
    return true;
}

static int openssl_gen_private_key(EVP_PKEY **key)
{
    OSSLMaterial m = {0};
    uint64_t status;
    bool ok = vive_url_ossl_private_key((uintptr_t)&m, OPENSSL_VERSION_NUMBER < 0x30000000L, AVERROR(ENOMEM), AVERROR(EINVAL), &status);
    *key = NULL;
    if (ok && !(int)status) { *key = m.key; m.key = NULL; }
    ossl_material_release(&m);
    return ok ? (int)status : AVERROR_BUG;
}

static int openssl_gen_certificate(EVP_PKEY *key, X509 **cert, char **fingerprint)
{
    OSSLMaterial m = { .key=key, .fingerprint=fingerprint };
    uint64_t status;
    bool ok = vive_url_ossl_certificate((uintptr_t)&m, AVERROR(ENOMEM), AVERROR(EINVAL), &status);
    *cert = NULL;
    if (ok && !(int)status) { *cert=m.cert; m.cert=NULL; }
    m.key = NULL;
    ossl_material_release(&m);
    return ok ? (int)status : AVERROR_BUG;
}

int ff_ssl_gen_key_cert(char *key, size_t nkey, char *cert, size_t ncert, char **fingerprint)
{
    OSSLMaterial m = { .out={key,cert}, .size={nkey,ncert}, .fingerprint=fingerprint };
    uint64_t status;
    bool ok = vive_url_ossl_make_material((uintptr_t)&m, OPENSSL_VERSION_NUMBER < 0x30000000L,
                                          AVERROR(ENOMEM), AVERROR(EINVAL), &status);
    ossl_material_release(&m);
    return ok ? (int)status : AVERROR_BUG;
}

int ff_ssl_read_key_cert(char *key_url, char *cert_url, char *key, size_t nkey,
                         char *cert, size_t ncert, char **fingerprint)
{
    OSSLMaterial m = { .url={key_url,cert_url}, .out={key,cert}, .size={nkey,ncert}, .fingerprint=fingerprint };
    uint64_t status;
    av_bprint_init(&m.text[0], 1, MAX_CERTIFICATE_SIZE);
    av_bprint_init(&m.text[1], 1, MAX_CERTIFICATE_SIZE);
    bool ok = vive_url_ossl_read_material((uintptr_t)&m, AVERROR(ENOMEM), AVERROR(EIO), &status);
    ossl_material_release(&m);
    av_bprint_finalize(&m.text[0], NULL);
    av_bprint_finalize(&m.text[1], NULL);
    return ok ? (int)status : AVERROR_BUG;
}
