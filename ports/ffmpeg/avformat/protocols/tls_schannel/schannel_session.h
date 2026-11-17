/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_sch_options(uint64_t ref,uint64_t *external,uint64_t *listen,uint64_t *datagram,
                         uint64_t *verify,uint64_t *store,uint64_t *memory,uint64_t *files)
{
    TLSContext *c=sch_ctx(ref); TLSShared *s=&c->tls_shared;
    *external=s->external_sock; *listen=s->listen; *datagram=s->is_dtls; *verify=s->verify;
    *store=c->cert_store_name && c->cert_store_subject; *memory=s->key_buf && s->cert_buf;
    *files=s->key_file && s->cert_file; return true;
}

bool ff_vive_sch_socket_open(uint64_t ref,uint64_t *rc)
{
    SchannelCall *job=sch_job(ref);
    *rc=ff_tls_open_underlying(&sch_ctx(ref)->tls_shared,job->h,job->uri,job->options); return true;
}

bool ff_vive_sch_identity(uint64_t ref,uint64_t source,uint64_t *rc)
{
    SchannelCall *job=sch_job(ref); TLSContext *c=sch_ctx(ref); TLSShared *s=&c->tls_shared;
    switch(source) {
    case 0: *rc=tls_cert_from_store(job->h,c->cert_store_name,c->cert_store_subject,&job->cert); break;
    case 1: *rc=tls_import_key_cert(s->key_buf,s->cert_buf,&job->key,&job->cert); break;
    case 2: *rc=tls_load_key_cert(s->key_file,s->cert_file,&job->key,&job->cert); break;
    case 3: *rc=tls_gen_self_signed(&job->key,&job->cert); break;
    }
    return true;
}

bool ff_vive_sch_acquire(uint64_t ref,uint64_t listen,uint64_t datagram,uint64_t verify,uint64_t *rc)
{
    SchannelCall *job=sch_job(ref); TLSContext *c=sch_ctx(ref); SCHANNEL_CRED cred={0};
    cred.dwVersion=SCHANNEL_CRED_VERSION;
    if(listen) {
        cred.cCreds=1; cred.paCred=&job->cert;
        cred.dwFlags=SCH_CRED_NO_SYSTEM_MAPPER | SCH_CRED_MANUAL_CRED_VALIDATION;
    } else {
        cred.dwFlags=verify ? SCH_CRED_AUTO_CRED_VALIDATION | SCH_CRED_REVOCATION_CHECK_CHAIN :
                         SCH_CRED_MANUAL_CRED_VALIDATION | SCH_CRED_IGNORE_NO_REVOCATION_CHECK | SCH_CRED_IGNORE_REVOCATION_OFFLINE;
    }
#if CONFIG_DTLS_PROTOCOL
    if(datagram) cred.grbitEnabledProtocols=listen?SP_PROT_DTLS1_X_SERVER:SP_PROT_DTLS1_X_CLIENT;
#endif
    *rc=AcquireCredentialsHandle(NULL,(TCHAR *)UNISP_NAME,listen?SECPKG_CRED_INBOUND:SECPKG_CRED_OUTBOUND,
                                 NULL,&cred,NULL,NULL,&c->cred_handle,&c->cred_timestamp);
    return true;
}

bool ff_vive_sch_release_identity(uint64_t ref)
{
    SchannelCall *job=sch_job(ref);
    if(job->cert) CertFreeCertificateContext(job->cert);
    if(job->key && NCryptDeleteKey(job->key,NCRYPT_SILENT_FLAG)!=ERROR_SUCCESS) NCryptFreeObject(job->key);
    return true;
}

bool ff_vive_sch_is_connected(uint64_t ref,uint64_t *connected,uint64_t *listen)
{
    TLSContext *c=sch_ctx(ref); *connected=c->connected; *listen=c->tls_shared.listen; return true;
}

bool ff_vive_sch_shutdown_token(uint64_t ref,uint64_t *rc)
{
    DWORD shutdown=SCHANNEL_SHUTDOWN; SecBuffer buf; SecBufferDesc desc;
    init_sec_buffer(&buf,SECBUFFER_TOKEN,&shutdown,sizeof(shutdown)); init_sec_buffer_desc(&desc,&buf,1);
    *rc=ApplyControlToken(&sch_ctx(ref)->ctxt_handle,&desc); return true;
}

bool ff_vive_sch_shutdown_step(uint64_t ref,uint64_t listen,uint64_t *again,uint64_t *code,uint64_t *size)
{
    SchannelCall *job=sch_job(ref); TLSContext *c=sch_ctx(ref); SecBufferDesc desc;
    ff_vive_sch_first_release(ref);
    init_sec_buffer(job->out,SECBUFFER_TOKEN,NULL,0); init_sec_buffer_desc(&desc,job->out,1);
    SECURITY_STATUS ret= listen ? AcceptSecurityContext(&c->cred_handle,&c->ctxt_handle,NULL,c->request_flags,0,
                                    &c->ctxt_handle,&desc,&c->context_flags,&c->ctxt_timestamp)
                               : InitializeSecurityContext(&c->cred_handle,&c->ctxt_handle,c->tls_shared.host,
                                    c->request_flags,0,0,NULL,0,&c->ctxt_handle,&desc,&c->context_flags,&c->ctxt_timestamp);
    *again=ret==SEC_I_CONTINUE_NEEDED
#ifdef SEC_I_MESSAGE_FRAGMENT
         || ret==SEC_I_MESSAGE_FRAGMENT
#endif
         ;
    *code=ret; *size=job->out[0].pvBuffer ? job->out[0].cbBuffer : 0; return true;
}

bool ff_vive_sch_shutdown_send(uint64_t ref,uint64_t size,uint64_t *rc) { return ff_vive_sch_first_send(ref,rc); }
bool ff_vive_sch_shutdown_done(uint64_t ref) { ff_vive_sch_first_release(ref); sch_ctx(ref)->connected=0; return true; }

bool ff_vive_sch_release(uint64_t ref)
{
    TLSContext *c=sch_ctx(ref); TLSShared *s=&c->tls_shared;
    DeleteSecurityContext(&c->ctxt_handle); FreeCredentialsHandle(&c->cred_handle);
    av_freep(&c->enc_buf); c->enc_buf_size=c->enc_buf_offset=0;
    av_freep(&c->dec_buf); c->dec_buf_size=c->dec_buf_offset=0;
    ff_vive_sch_clear_queue(ref);
    if(!s->is_dtls) ffurl_closep(&s->tcp); else if(!s->external_sock) ffurl_closep(&s->udp);
    return true;
}

static int tls_handshake_loop(URLContext *h,int initial)
{
    SchannelCall job={.h=h}; uint64_t rc;
    return vive_url_schannel_handshake_loop((uintptr_t)&job,initial,&rc) ? (int)rc : AVERROR_BUG;
}

static int tls_handshake(URLContext *h)
{
    SchannelCall job={.h=h}; uint64_t rc;
    return vive_url_schannel_handshake((uintptr_t)&job,&rc) ? (int)rc : AVERROR_BUG;
}

static int tls_open(URLContext *h,const char *uri,int flags,AVDictionary **options)
{
    SchannelCall job={.h=h,.uri=uri,.options=options}; uint64_t rc;
    return vive_url_schannel_open((uintptr_t)&job,&rc) ? (int)rc : AVERROR_BUG;
}

#if CONFIG_DTLS_PROTOCOL
static int dtls_open(URLContext *h,const char *uri,int flags,AVDictionary **options)
{
    ((TLSContext *)h->priv_data)->tls_shared.is_dtls=1;
    return tls_open(h,uri,flags,options);
}
#endif

static int tls_close(URLContext *h)
{
    SchannelCall job={.h=h}; uint64_t rc;
    return vive_url_schannel_close((uintptr_t)&job,&rc) ? (int)rc : AVERROR_BUG;
}

static int tls_read(URLContext *h,uint8_t *dst,int size)
{
    SchannelCall job={.h=h,.dst=dst}; uint64_t rc;
    return vive_url_schannel_read((uintptr_t)&job,size,SCHANNEL_FREE_BUFFER_SIZE,&rc) ? (int)rc : AVERROR_BUG;
}

static int tls_write(URLContext *h,const uint8_t *src,int size)
{
    SchannelCall job={.h=h,.src=src}; uint64_t rc;
    return vive_url_schannel_write((uintptr_t)&job,size,&rc) ? (int)rc : AVERROR_BUG;
}
