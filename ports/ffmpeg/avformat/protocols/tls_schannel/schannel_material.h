/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SchMaterial {
    char *key_url, *cert_url, *out_key, *out_cert, **fingerprint;
    size_t key_size, cert_size;
    NCRYPT_KEY_HANDLE key;
    PCCERT_CONTEXT cert;
} SchMaterial;

bool ff_vive_sch_crypto_step(uint64_t ref,uint64_t step,uint64_t *rc)
{
    SchMaterial *m=(SchMaterial *)(uintptr_t)ref;
    switch(step) {
    case 0: *rc=tls_gen_self_signed(&m->key,&m->cert); break;
    case 1: *rc=tls_load_key_cert(m->key_url,m->cert_url,&m->key,&m->cert); break;
    case 2: *rc=tls_export_key_cert(m->key,m->cert,m->out_key,m->key_size,m->out_cert,m->cert_size,m->fingerprint); break;
    }
    return true;
}

bool ff_vive_sch_material_release(uint64_t ref)
{
    SchMaterial *m=(SchMaterial *)(uintptr_t)ref;
    if(m->key && NCryptDeleteKey(m->key,NCRYPT_SILENT_FLAG)!=ERROR_SUCCESS) NCryptFreeObject(m->key);
    if(m->cert) CertFreeCertificateContext(m->cert);
    return true;
}

static int sch_export(SchMaterial *m,int generate)
{
    uint64_t rc;
    return vive_url_schannel_materials((uintptr_t)m,generate,&rc)?(int)rc:AVERROR_BUG;
}

int ff_ssl_read_key_cert(char *ku,char *cu,char *key,size_t nk,char *cert,size_t nc,char **fingerprint)
{
    SchMaterial m={.key_url=ku,.cert_url=cu,.out_key=key,.out_cert=cert,.key_size=nk,.cert_size=nc,.fingerprint=fingerprint};
    return sch_export(&m,0);
}

int ff_ssl_gen_key_cert(char *key,size_t nk,char *cert,size_t nc,char **fingerprint)
{
    SchMaterial m={.out_key=key,.out_cert=cert,.key_size=nk,.cert_size=nc,.fingerprint=fingerprint};
    return sch_export(&m,1);
}
