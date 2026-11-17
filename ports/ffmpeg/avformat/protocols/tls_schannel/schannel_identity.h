/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct SchIdentity {
    NCRYPT_KEY_HANDLE key;
    PCCERT_CONTEXT cert;
    NCRYPT_PROV_HANDLE provider;
    CERT_NAME_BLOB subject;
    CERT_EXTENSION extensions[4];
    char *der[2];
    int der_len[2];
    const char *pem[2], *url[2];
    AVBPrint input[2];
    char *out[2], **fingerprint;
    size_t capacity[2];
    DWORD exported;
} SchIdentity;

static SchIdentity *sch_id(uint64_t ref) { return (SchIdentity *)(uintptr_t)ref; }

static int cng_result(SECURITY_STATUS status, const char *api)
{
    if(status == ERROR_SUCCESS) return 0;
    av_log(NULL,AV_LOG_ERROR,"%s failed(0x%lx)\n",api,status);
    return AVERROR_EXTERNAL;
}

bool ff_vive_sch_ksp(uint64_t ref,uint64_t *rc)
{
    *rc=cng_result(NCryptOpenStorageProvider(&sch_id(ref)->provider,MS_KEY_STORAGE_PROVIDER,0),"NCryptOpenStorageProvider"); return true;
}

bool ff_vive_sch_create_key(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);
    *rc=cng_result(NCryptCreatePersistedKey(m->provider,&m->key,BCRYPT_ECDSA_P256_ALGORITHM,FF_NCRYPT_TEMP_KEY_NAME,
                    0,NCRYPT_OVERWRITE_KEY_FLAG),"NCryptCreatePersistedKey"); return true;
}

bool ff_vive_sch_key_property(uint64_t ref,uint64_t which,uint64_t *rc)
{
    DWORD value=which ? NCRYPT_ALLOW_ALL_USAGES : NCRYPT_ALLOW_EXPORT_FLAG | NCRYPT_ALLOW_PLAINTEXT_EXPORT_FLAG;
    *rc=cng_result(NCryptSetProperty(sch_id(ref)->key,which?NCRYPT_KEY_USAGE_PROPERTY:NCRYPT_EXPORT_POLICY_PROPERTY,
                   (PBYTE)&value,sizeof(value),0),"NCryptSetProperty"); return true;
}

bool ff_vive_sch_finalize_key(uint64_t ref,uint64_t *rc)
{
    *rc=cng_result(NCryptFinalizeKey(sch_id(ref)->key,0),"NCryptFinalizeKey"); return true;
}

bool ff_vive_sch_subject(uint64_t ref,uint64_t *rc)
{
    CERT_NAME_BLOB *name=&sch_id(ref)->subject;
    if(!CertStrToNameA(X509_ASN_ENCODING,"CN=lavf",0,NULL,NULL,&name->cbData,NULL)) {
        av_log(NULL,AV_LOG_ERROR,"Initial subj init failed\n"); *rc=AVERROR_EXTERNAL; return true;
    }
    name->pbData=av_malloc(name->cbData);
    if(!name->pbData) { *rc=AVERROR(ENOMEM); return true; }
    if(!CertStrToNameA(X509_ASN_ENCODING,"CN=lavf",0,NULL,name->pbData,&name->cbData,NULL)) {
        av_log(NULL,AV_LOG_ERROR,"Subj init failed\n"); *rc=AVERROR_EXTERNAL; return true;
    }
    *rc=0; return true;
}

bool ff_vive_sch_extension(uint64_t ref,uint64_t index,uint64_t *rc)
{
    CERT_EXTENSION *ext=&sch_id(ref)->extensions[index];
    LPSTR purposes[]={ (LPSTR)szOID_PKIX_KP_SERVER_AUTH };
    CERT_ENHKEY_USAGE eku={1,purposes};
    BYTE usage=CERT_KEY_ENCIPHERMENT_KEY_USAGE|CERT_DIGITAL_SIGNATURE_KEY_USAGE;
    CRYPT_BIT_BLOB bits={1,&usage,0};
    CERT_BASIC_CONSTRAINTS2_INFO constraints={0};
    CERT_ALT_NAME_ENTRY host={.dwAltNameChoice=CERT_ALT_NAME_DNS_NAME,.pwszDNSName=(LPWSTR)L"localhost"};
    CERT_ALT_NAME_INFO names={1,&host};
    const void *const values[]={&eku,&bits,&constraints,&names};
    LPCSTR const types[]={X509_ENHANCED_KEY_USAGE,X509_BITS,X509_BASIC_CONSTRAINTS2,X509_ALTERNATE_NAME};
    LPSTR const ids[]={(LPSTR)szOID_ENHANCED_KEY_USAGE,(LPSTR)szOID_KEY_USAGE,(LPSTR)szOID_BASIC_CONSTRAINTS2,(LPSTR)szOID_SUBJECT_ALT_NAME2};
    if(!CryptEncodeObjectEx(X509_ASN_ENCODING,types[index],values[index],CRYPT_ENCODE_ALLOC_FLAG,NULL,
                            &ext->Value.pbData,&ext->Value.cbData)) {
        av_log(NULL,AV_LOG_ERROR,"CryptEncodeObjectEx for %s failed\n",index ? "KU" : "EKU");
        *rc=AVERROR_EXTERNAL;
    } else { ext->pszObjId=ids[index]; ext->fCritical=TRUE; *rc=0; }
    return true;
}

static CRYPT_KEY_PROV_INFO sch_prov_info(void)
{
    CRYPT_KEY_PROV_INFO provider={0};
    provider.pwszProvName=(LPWSTR)MS_KEY_STORAGE_PROVIDER;
    provider.pwszContainerName=(LPWSTR)FF_NCRYPT_TEMP_KEY_NAME;
    provider.dwFlags=CERT_SET_KEY_CONTEXT_PROP_ID;
    return provider;
}

bool ff_vive_sch_sign(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);
    CERT_EXTENSIONS exts={4,m->extensions}; CRYPT_KEY_PROV_INFO provider=sch_prov_info();
    CRYPT_ALGORITHM_IDENTIFIER sig={ .pszObjId=(LPSTR)szOID_ECDSA_SHA256 };
    m->cert=CertCreateSelfSignCertificate(m->key,&m->subject,0,&provider,&sig,NULL,NULL,&exts);
    *rc=m->cert?0:AVERROR_EXTERNAL;
    if(!m->cert) av_log(NULL,AV_LOG_ERROR,"CertCreateSelfSignCertificate failed: %lu\n",GetLastError());
    return true;
}

bool ff_vive_sch_decode_pem(uint64_t ref,uint64_t cert,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref); *rc=pem_to_der(m->pem[cert],&m->der[cert],&m->der_len[cert]); return true;
}

bool ff_vive_sch_import_key(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);
    NCryptBuffer item={sizeof(FF_NCRYPT_TEMP_KEY_NAME),NCRYPTBUFFER_PKCS_KEY_NAME,(LPWSTR)FF_NCRYPT_TEMP_KEY_NAME};
    NCryptBufferDesc params={NCRYPTBUFFER_VERSION,1,&item};
    *rc=cng_result(NCryptImportKey(m->provider,0,NCRYPT_PKCS8_PRIVATE_KEY_BLOB,&params,&m->key,
                       (BYTE *)m->der[0],m->der_len[0],NCRYPT_DO_NOT_FINALIZE_FLAG|NCRYPT_OVERWRITE_KEY_FLAG),"NCryptImportKey");
    return true;
}

bool ff_vive_sch_import_cert(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);
    m->cert=CertCreateCertificateContext(X509_ASN_ENCODING|PKCS_7_ASN_ENCODING,(BYTE *)m->der[1],m->der_len[1]);
    *rc=m->cert?0:AVERROR_EXTERNAL;
    if(!m->cert) av_log(NULL,AV_LOG_ERROR,"CertCreateCertificateContext failed: %lu\n",GetLastError());
    return true;
}

bool ff_vive_sch_attach_key(uint64_t ref,uint64_t index,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref); CRYPT_KEY_PROV_INFO info=sch_prov_info();
    DWORD which=index?CERT_KEY_PROV_INFO_PROP_ID:CERT_NCRYPT_KEY_HANDLE_PROP_ID;
    BOOL ok=CertSetCertificateContextProperty(m->cert,which,0,index?(void *)&info:(void *)&m->key);
    if(!ok) av_log(NULL,AV_LOG_ERROR,"CertSetCertificateContextProperty(%s) failed: %lu\n",
                    index?"CERT_KEY_PROV_INFO_PROP_ID":"CERT_NCRYPT_KEY_HANDLE_PROP_ID",GetLastError());
    *rc=ok?0:AVERROR_EXTERNAL; return true;
}

bool ff_vive_sch_finish_identity(uint64_t ref,uint64_t failed)
{
    SchIdentity *m=sch_id(ref);
    if(failed) {
        if(m->key && NCryptDeleteKey(m->key,NCRYPT_SILENT_FLAG)!=ERROR_SUCCESS) NCryptFreeObject(m->key);
        if(m->cert) CertFreeCertificateContext(m->cert);
        m->key=0; m->cert=NULL;
    }
    if(m->provider) NCryptFreeObject(m->provider);
    av_freep(&m->subject.pbData);
    for(int i=0;i<4;i++) if(m->extensions[i].Value.pbData) LocalFree(m->extensions[i].Value.pbData);
    av_freep(&m->der[0]); av_freep(&m->der[1]); return true;
}

static int sch_identity_out(SchIdentity *m,NCRYPT_KEY_HANDLE *key,PCCERT_CONTEXT *cert,int generate)
{
    uint64_t rc;
    bool ok=vive_url_schannel_identity((uintptr_t)m,generate,&rc);
    *key=m->key; *cert=m->cert; return ok?(int)rc:AVERROR_BUG;
}

static int tls_gen_self_signed(NCRYPT_KEY_HANDLE *key,PCCERT_CONTEXT *cert)
{
    SchIdentity m={0}; return sch_identity_out(&m,key,cert,1);
}

static int tls_import_key_cert(char *key_buf,char *cert_buf,NCRYPT_KEY_HANDLE *key,PCCERT_CONTEXT *cert)
{
    SchIdentity m={.pem={key_buf,cert_buf}}; return sch_identity_out(&m,key,cert,0);
}

bool ff_vive_sch_read_url(uint64_t ref,uint64_t cert,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref); int result=ff_url_read_all(m->url[cert],&m->input[cert]);
    if(result<0) av_log(NULL,AV_LOG_ERROR,"Failed to open %s file %s\n",cert?"cert":"key",m->url[cert]);
    m->pem[cert]=m->input[cert].str; *rc=result; return true;
}
bool ff_vive_sch_finish_input(uint64_t ref)
{
    SchIdentity *m=sch_id(ref); for(int i=0;i<2;i++) av_bprint_finalize(&m->input[i],NULL); return true;
}

static int tls_load_key_cert(char *key_url,char *cert_url,NCRYPT_KEY_HANDLE *key,PCCERT_CONTEXT *cert)
{
    SchIdentity m={.url={key_url,cert_url}};uint64_t rc;
    for(int i=0;i<2;i++) av_bprint_init(&m.input[i],1,MAX_CERTIFICATE_SIZE);
    bool ok=vive_url_schannel_load((uintptr_t)&m,&rc); *key=m.key;*cert=m.cert;return ok?(int)rc:AVERROR_BUG;
}

bool ff_vive_sch_export_key(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);DWORD n=0;
    int s=cng_result(NCryptExportKey(m->key,0,NCRYPT_PKCS8_PRIVATE_KEY_BLOB,NULL,NULL,0,&n,0),"Initial NCryptExportKey");
    if(s==0){
        m->der[0]=av_malloc(n);
        if(!m->der[0]) s=AVERROR(ENOMEM);
        else s=cng_result(NCryptExportKey(m->key,0,NCRYPT_PKCS8_PRIVATE_KEY_BLOB,NULL,(BYTE *)m->der[0],n,&n,0),"Initial NCryptExportKey");
    }
    m->exported=n; *rc=s;return true;
}
bool ff_vive_sch_write_pem(uint64_t ref,uint64_t cert,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);
    *rc=der_to_pem(cert?(const char *)m->cert->pbCertEncoded:m->der[0],
                   cert?m->cert->cbCertEncoded:m->exported,cert?"CERTIFICATE":"PRIVATE KEY",m->out[cert],m->capacity[cert]);
    return true;
}
bool ff_vive_sch_fingerprint(uint64_t ref,uint64_t *rc)
{
    SchIdentity *m=sch_id(ref);*rc=der_to_fingerprint((char *)m->cert->pbCertEncoded,m->cert->cbCertEncoded,m->fingerprint);return true;
}
bool ff_vive_sch_finish_export(uint64_t ref) { av_freep(&sch_id(ref)->der[0]); return true; }

static int tls_export_key_cert(NCRYPT_KEY_HANDLE key,PCCERT_CONTEXT cert,char *out_key,size_t nk,
                               char *out_cert,size_t nc,char **fingerprint)
{
    SchIdentity m={.key=key,.cert=cert,.out={out_key,out_cert},.capacity={nk,nc},.fingerprint=fingerprint};
    uint64_t result;return vive_url_schannel_export((uintptr_t)&m,&result)?(int)result:AVERROR_BUG;
}
