/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_mbedtls.h>
#include <mbedtls/sha256.h>

typedef struct MbedKey {
    mbedtls_pk_context *key;
    mbedtls_entropy_context entropy;
    mbedtls_ctr_drbg_context random;
} MbedKey;

typedef struct MbedCert {
    MbedKey key;
    mbedtls_x509write_cert crt;
    unsigned char serial[20];
    char *out;
    size_t size;
} MbedCert;

typedef struct MbedPEM {
    mbedtls_pk_context key;
    char *target[2], *url[2], **fingerprint;
    size_t size[2];
    AVBPrint input[2];
} MbedPEM;

bool ff_vive_mbed_key_action(uint64_t ref,uint64_t stage,uint64_t *status)
{
    MbedKey *k=(MbedKey *)(uintptr_t)ref;
    int ret;
    switch (stage) {
    case 0:ret=mbedtls_ctr_drbg_seed(&k->random,mbedtls_entropy_func,&k->entropy,NULL,0);break;
    case 1:ret=mbedtls_pk_setup(k->key,mbedtls_pk_info_from_type(MBEDTLS_PK_ECKEY));break;
    default:ret=mbedtls_ecp_gen_key(MBEDTLS_ECP_DP_SECP256R1,mbedtls_pk_ec(*k->key),mbedtls_ctr_drbg_random,&k->random);break;
    }
    *status=ret;return true;
}

static int mbed_make_key(mbedtls_pk_context *key)
{
    MbedKey k={.key=key};
    uint64_t status;
    mbedtls_entropy_init(&k.entropy);mbedtls_ctr_drbg_init(&k.random);
    bool ok=vive_url_mbed_key((uintptr_t)&k,&status);
    mbedtls_ctr_drbg_free(&k.random);mbedtls_entropy_free(&k.entropy);
    return ok?(int)status:AVERROR_BUG;
}

bool ff_vive_mbed_cert_action(uint64_t ref,uint64_t stage,uint64_t *status)
{
    MbedCert *c=(MbedCert *)(uintptr_t)ref;
    int ret=0;
    switch (stage) {
    case 0:ret=mbedtls_ctr_drbg_seed(&c->key.random,mbedtls_entropy_func,&c->key.entropy,NULL,0);break;
    case 1:mbedtls_x509write_crt_set_subject_key(&c->crt,c->key.key);
           mbedtls_x509write_crt_set_issuer_key(&c->crt,c->key.key);break;
    case 2:ret=mbedtls_x509write_crt_set_subject_name(&c->crt,"CN=lavf");break;
    case 3:ret=mbedtls_x509write_crt_set_issuer_name(&c->crt,"CN=lavf");break;
    case 4:mbedtls_x509write_crt_set_version(&c->crt,MBEDTLS_X509_CRT_VERSION_3);
           mbedtls_x509write_crt_set_md_alg(&c->crt,MBEDTLS_MD_SHA256);break;
    case 5:ret=av_random_bytes(c->serial,sizeof(c->serial));break;
    case 6:ret=mbedtls_x509write_crt_set_serial_raw(&c->crt,c->serial,sizeof(c->serial));break;
    case 7:{
        time_t now=time(NULL);struct tm tm;
        char earlier[16],later[16];
        gmtime_r(&now,&tm);
        strftime(earlier,sizeof(earlier),"%Y%m%d%H%M%S",&tm);
        tm.tm_year++;
        strftime(later,sizeof(later),"%Y%m%d%H%M%S",&tm);
        ret=mbedtls_x509write_crt_set_validity(&c->crt,earlier,later);
        break;
    }
    default:ret=mbedtls_x509write_crt_pem(&c->crt,(unsigned char *)c->out,c->size,mbedtls_ctr_drbg_random,&c->key.random);break;
    }
    *status=ret;return true;
}

static int mbed_make_cert(mbedtls_pk_context *key,char *out,size_t size)
{
    MbedCert c={.key={.key=key},.out=out,.size=size};
    uint64_t status;
    mbedtls_entropy_init(&c.key.entropy);mbedtls_ctr_drbg_init(&c.key.random);mbedtls_x509write_crt_init(&c.crt);
    bool ok=vive_url_mbed_certificate((uintptr_t)&c,&status);
    mbedtls_x509write_crt_free(&c.crt);mbedtls_ctr_drbg_free(&c.key.random);mbedtls_entropy_free(&c.key.entropy);
    return ok?(int)status:AVERROR_BUG;
}

static int mbed_fingerprint(const char *text,size_t length,char **result)
{
    mbedtls_x509_crt c;
    unsigned char digest[32];
    mbedtls_x509_crt_init(&c);
    int ret=mbedtls_x509_crt_parse(&c,(const unsigned char *)text,length+1);
    if (!ret && result)
        ret=mbedtls_sha256(c.raw.p,c.raw.len,digest,0);
    mbedtls_x509_crt_free(&c);
    if (ret) return AVERROR(EINVAL);
    if (result) {
        char *str=av_malloc(sizeof(digest)*3);
        uint64_t written;
        if (!str) return AVERROR(ENOMEM);
        if (!vive_url_mbed_fingerprint(digest,sizeof(digest),(uint8_t *)str,sizeof(digest)*3,&written)) {
            av_free(str);
            return AVERROR_BUG;
        }
        *result=str;
    }
    return 0;
}

bool ff_vive_mbed_material_error(uint64_t ref,uint64_t area,uint64_t stage,uint64_t status)
{
    static const char *const key[]={"mbedtls_ctr_drbg_seed","mbedtls_pk_setup","mbedtls_ecp_gen_key"};
    static const char *const cert[]={"mbedtls_ctr_drbg_seed",NULL,"mbedtls_x509write_crt_set_subject_name",
        "mbedtls_x509write_crt_set_issuer_name",NULL,"av_random_bytes","mbedtls_x509write_crt_set_serial_raw",
        "mbedtls_x509write_crt_set_validity","mbedtls_x509write_crt_pem"};
    if (area<2) av_log(NULL,AV_LOG_ERROR,"%s returned %d\n",area?cert[stage]:key[stage],(int)status);
    else if (area==2) av_log(NULL,AV_LOG_ERROR,"TLS: Failed to generate fingerprint\n");
    else if (stage==2) av_log(NULL,AV_LOG_ERROR,"TLS: Key or Cert buffer is too small\n");
    else av_log(NULL,AV_LOG_ERROR,"TLS: Failed to open %s file %s\n",stage?"cert":"key",((MbedPEM *)(uintptr_t)ref)->url[stage]);
    return true;
}

bool ff_vive_mbed_pem_read(uint64_t ref,uint64_t field,uint64_t *status,uint64_t *length)
{
    MbedPEM *p=(MbedPEM *)(uintptr_t)ref;
    *status=ff_url_read_all(p->url[field],&p->input[field]);
    *length=p->input[field].len;return true;
}

bool ff_vive_mbed_material_action(uint64_t ref,uint64_t stage,uint64_t *status)
{
    MbedPEM *p=(MbedPEM *)(uintptr_t)ref;
    int ret=0;
    switch (stage) {
    case 0:ret=mbed_make_key(&p->key);break;
    case 1:ret=mbedtls_pk_write_key_pem(&p->key,(unsigned char *)p->target[0],p->size[0]);break;
    case 2:ret=mbed_make_cert(&p->key,p->target[1],p->size[1]);break;
    case 3:ret=mbed_fingerprint(p->target[1],strlen(p->target[1]),p->fingerprint);break;
    case 4:ret=mbed_fingerprint(p->input[1].str,p->input[1].len,p->fingerprint);break;
    default:
        for (int i=0;i<2;i++)
            if (!vive_url_mbed_copy_pem((uint8_t *)p->input[i].str,p->input[i].len,(uint8_t *)p->target[i],p->size[i]))
                return false;
    }
    *status=ret;return true;
}

int ff_ssl_read_key_cert(char *key_url,char *cert_url,char *key_buf,size_t key_sz,char *cert_buf,size_t cert_sz,char **fp)
{
    MbedPEM p={.url={key_url,cert_url},.target={key_buf,cert_buf},.size={key_sz,cert_sz},.fingerprint=fp};
    uint64_t status;
    for (int i=0;i<2;i++) av_bprint_init(&p.input[i],1,MAX_CERTIFICATE_SIZE);
    bool ok=vive_url_mbed_load((uintptr_t)&p,key_sz,cert_sz,AVERROR_BUFFER_TOO_SMALL,&status);
    for (int i=0;i<2;i++) av_bprint_finalize(&p.input[i],NULL);
    return ok?(int)status:AVERROR_BUG;
}

int ff_ssl_gen_key_cert(char *key_buf,size_t key_sz,char *cert_buf,size_t cert_sz,char **fp)
{
    MbedPEM p={.target={key_buf,cert_buf},.size={key_sz,cert_sz},.fingerprint=fp};
    uint64_t status;
    mbedtls_pk_init(&p.key);
    bool ok=vive_url_mbed_generate((uintptr_t)&p,&status);
    mbedtls_pk_free(&p.key);
    return ok?(int)status:AVERROR_BUG;
}
