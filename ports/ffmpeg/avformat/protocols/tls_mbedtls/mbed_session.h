/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_mbedtls.h>

typedef struct MbedOp {
    URLContext *h;
    const char *uri;
    AVDictionary **options;
    char *pem;
    uint8_t *read;
    const uint8_t *write;
    int size;
} MbedOp;

static URLContext *mbed_socket(TLSContext *c)
{
    return c->tls_shared.is_dtls ? c->tls_shared.udp : c->tls_shared.tcp;
}

static void mbed_debug(void *ctx,int lvl,const char *file,int line,const char *msg)
{
    av_log(ctx,lvl>=4?AV_LOG_TRACE:AV_LOG_DEBUG,"%s:%d: %s",av_basename(file),line,msg);
}

bool ff_vive_mbed_peer_address(uint64_t ref,uint64_t *status)
{
    TLSContext *c=(TLSContext *)(uintptr_t)ref;
    ff_udp_get_last_recv_addr(c->tls_shared.udp,&c->dest_addr,&c->dest_addr_len);
    int ret=ff_udp_set_remote_addr(c->tls_shared.udp,(struct sockaddr *)&c->dest_addr,c->dest_addr_len,1);
    if (ret<0) av_log(c,AV_LOG_ERROR,"Failed connecting udp context\n");
    else av_log(c,AV_LOG_TRACE,"Set UDP remote addr on UDP socket, now 'connected'\n");
    *status=ret;return true;
}

bool ff_vive_mbed_callback_notice(uint64_t ref,uint64_t writing,uint64_t raw)
{
    av_log(mbed_socket((TLSContext *)(uintptr_t)ref),AV_LOG_ERROR,"%s returned 0x%x\n",writing?"ffurl_write":"ffurl_read",(unsigned)raw);
    errno=EIO;
    return true;
}

static int mbed_callback(TLSContext *c,int raw,int writing,size_t n)
{
    URLContext *h=mbed_socket(c);
    unsigned kind=raw==AVERROR(EAGAIN)?1:raw==AVERROR_EXIT?2:(raw==AVERROR(EPIPE)||raw==AVERROR(ECONNRESET))?3:raw==AVERROR_EOF?4:0;
    uint64_t got;
    return vive_url_mbed_transport((uintptr_t)c,raw,kind,writing,
        !c->tls_shared.is_dtls||!c->tls_shared.listen||c->dest_addr_len,h->max_packet_size,n,
        writing?MBEDTLS_ERR_SSL_WANT_WRITE:MBEDTLS_ERR_SSL_WANT_READ,MBEDTLS_ERR_SSL_BUFFER_TOO_SMALL,
        MBEDTLS_ERR_NET_CONN_RESET,MBEDTLS_ERR_NET_SEND_FAILED,&got)?(int)got:MBEDTLS_ERR_NET_SEND_FAILED;
}

static int mbed_send(void *ctx,const unsigned char *buf,size_t n)
{
    return mbed_callback(ctx,ffurl_write(mbed_socket(ctx),buf,n),1,n);
}

static int mbed_recv(void *ctx,unsigned char *buf,size_t n)
{
    return mbed_callback(ctx,ffurl_read(mbed_socket(ctx),buf,n),0,n);
}

#if defined(MBEDTLS_SSL_DTLS_SRTP)
static const mbedtls_ssl_srtp_profile mbed_profiles[]={MBEDTLS_TLS_SRTP_AES128_CM_HMAC_SHA1_80,MBEDTLS_TLS_SRTP_UNSET};

static void mbed_export_secret(void *ctx,mbedtls_ssl_key_export_type type,const unsigned char *secret,size_t n,
                               const unsigned char client[32],const unsigned char server[32],mbedtls_tls_prf_types prf)
{
    dtls_srtp_keys *key=ctx;
    uint64_t saved=0;
    if (vive_url_mbed_secret(secret,n,client,32,server,32,key->master_secret,sizeof(key->master_secret),
                             key->randbytes,sizeof(key->randbytes),&saved) && saved)
        key->tls_prf_type=prf;
}
#endif

typedef struct MbedExport { URLContext *h; char *out; size_t len; } MbedExport;

bool ff_vive_mbed_derive(uint64_t ref,uint64_t *status)
{
#ifdef MBEDTLS_SSL_DTLS_SRTP
    MbedExport *op=(MbedExport *)(uintptr_t)ref;
    dtls_srtp_keys *k=&((TLSContext *)op->h->priv_data)->srtp_key;
    *status=mbedtls_ssl_tls_prf(k->tls_prf_type,k->master_secret,sizeof(k->master_secret),"EXTRACTOR-dtls_srtp",
                                k->randbytes,sizeof(k->randbytes),(uint8_t *)op->out,op->len);
#else
    *status=AVERROR(ENOSYS);
#endif
    return true;
}

bool ff_vive_mbed_export_notice(uint64_t ref,uint64_t raw)
{
    MbedExport *op=(MbedExport *)(uintptr_t)ref;
    if ((int)raw==AVERROR(ENOSYS)) av_log(op->h,AV_LOG_ERROR,"DTLS-SRTP is not supported in this mbedtls build\n");
    else av_log(op->h,AV_LOG_ERROR,"mbedtls_ssl_tls_prf returned %d\n",(int)raw);
    return true;
}

int ff_dtls_export_materials(URLContext *h,char *dst,size_t size)
{
    MbedExport op={h,dst,size};
#ifdef MBEDTLS_SSL_DTLS_SRTP
    int available=1;
#else
    int available=0;
#endif
    uint64_t status;
    return vive_url_mbed_export((uintptr_t)&op,available,AVERROR(ENOSYS),AVERROR(EINVAL),&status)?(int)status:AVERROR_BUG;
}

bool ff_vive_mbed_settings(uint64_t ref,uint64_t *external,uint64_t *datagram,uint64_t *listener,uint64_t *verify,
                           uint64_t *features,uint64_t *version,uint64_t *mtu)
{
    MbedOp *op=(MbedOp *)(uintptr_t)ref;
    TLSShared *s=&((TLSContext *)op->h->priv_data)->tls_shared;
    *external=!!s->external_sock;*datagram=!!s->is_dtls;*listener=!!s->listen;*verify=!!s->verify;*mtu=s->mtu;
    *features=(s->ca_file?1:0)|(s->cert_file?2:0)|(s->cert_buf?4:0)|(s->key_file?8:0)|(s->key_buf?16:0)|
              (s->numerichost?32:0)|(av_log_get_level()>=AV_LOG_DEBUG?64:0)|(s->use_srtp?128:0);
#ifdef MBEDTLS_SSL_PROTO_TLS1_3
    *version=mbedtls_version_get_number();
#else
    *version=0;
#endif
    return true;
}

bool ff_vive_mbed_configure(uint64_t ref,uint64_t stage,uint64_t arg,uint64_t *result)
{
    MbedOp *op=(MbedOp *)(uintptr_t)ref;
    TLSContext *c=op->h->priv_data;
    TLSShared *s=&c->tls_shared;
    int ret=0;
    switch (stage) {
    case 0:ret=ff_tls_open_underlying(s,op->h,op->uri,op->options);break;
    case 1:
#ifdef MBEDTLS_PSA_CRYPTO_C
        ret=psa_crypto_init();
#endif
        break;
    case 2:mbedtls_ssl_init(&c->ssl_context);mbedtls_ssl_config_init(&c->ssl_config);
        mbedtls_entropy_init(&c->entropy_context);mbedtls_ctr_drbg_init(&c->ctr_drbg_context);
        mbedtls_x509_crt_init(&c->ca_cert);mbedtls_x509_crt_init(&c->own_cert);mbedtls_pk_init(&c->priv_key);break;
    case 3:mbedtls_ssl_conf_dbg(&c->ssl_config,mbed_debug,mbed_socket(c));break;
    case 4:ret=mbedtls_x509_crt_parse_file(&c->ca_cert,s->ca_file);break;
    case 5:ret=mbedtls_x509_crt_parse_file(&c->own_cert,s->cert_file);break;
    case 6:ret=mbedtls_x509_crt_parse(&c->own_cert,(unsigned char *)s->cert_buf,strlen(s->cert_buf)+1);break;
    case 7:ret=mbedtls_ctr_drbg_seed(&c->ctr_drbg_context,mbedtls_entropy_func,&c->entropy_context,NULL,0);break;
    case 8:ret=mbedtls_pk_parse_keyfile(&c->priv_key,s->key_file,c->priv_key_pw
#if MBEDTLS_VERSION_MAJOR >= 3
        ,mbedtls_ctr_drbg_random,&c->ctr_drbg_context
#endif
        );break;
    case 9:ret=mbedtls_pk_parse_key(&c->priv_key,(unsigned char *)s->key_buf,strlen(s->key_buf)+1,NULL,0
#if MBEDTLS_VERSION_MAJOR >= 3
        ,mbedtls_ctr_drbg_random,&c->ctr_drbg_context
#endif
        );break;
    case 10:ret=mbed_make_key(&c->priv_key);break;
    case 11:ret=mbed_make_cert(&c->priv_key,op->pem,4096);break;
    case 12:ret=mbedtls_x509_crt_parse(&c->own_cert,(unsigned char *)op->pem,strlen(op->pem)+1);break;
    case 13:ret=mbedtls_ssl_config_defaults(&c->ssl_config,arg&2?MBEDTLS_SSL_IS_SERVER:MBEDTLS_SSL_IS_CLIENT,
                                             arg&1?MBEDTLS_SSL_TRANSPORT_DATAGRAM:MBEDTLS_SSL_TRANSPORT_STREAM,MBEDTLS_SSL_PRESET_DEFAULT);break;
    case 14:
#ifdef MBEDTLS_SSL_PROTO_TLS1_3
        av_log(op->h,AV_LOG_INFO,"Forcing TLSv1.2 because certificate verification is disabled\n");
        mbedtls_ssl_conf_max_tls_version(&c->ssl_config,MBEDTLS_SSL_VERSION_TLS1_2);
#endif
        break;
    case 15:mbedtls_ssl_conf_authmode(&c->ssl_config,arg?MBEDTLS_SSL_VERIFY_OPTIONAL:MBEDTLS_SSL_VERIFY_NONE);break;
    case 16:mbedtls_ssl_conf_rng(&c->ssl_config,mbedtls_ctr_drbg_random,&c->ctr_drbg_context);
            mbedtls_ssl_conf_ca_chain(&c->ssl_config,&c->ca_cert,NULL);break;
    case 17:ret=mbedtls_ssl_conf_own_cert(&c->ssl_config,&c->own_cert,&c->priv_key);break;
    case 18:mbedtls_ssl_conf_dtls_cookies(&c->ssl_config,NULL,NULL,NULL);break;
    case 19:
#ifdef MBEDTLS_SSL_DTLS_SRTP
        ret=mbedtls_ssl_conf_dtls_srtp_protection_profiles(&c->ssl_config,mbed_profiles);
        if (!ret) mbedtls_ssl_set_export_keys_cb(&c->ssl_context,mbed_export_secret,&c->srtp_key);
#else
        ret=AVERROR(ENOSYS);
#endif
        break;
    case 20:ret=mbedtls_ssl_setup(&c->ssl_context,&c->ssl_config);break;
    case 21:ret=mbedtls_ssl_set_hostname(&c->ssl_context,s->host);break;
    case 22:mbedtls_ssl_set_bio(&c->ssl_context,c,mbed_send,mbed_recv,NULL);break;
    case 23:mbedtls_ssl_set_timer_cb(&c->ssl_context,&c->timer,mbedtls_timing_set_delay,mbedtls_timing_get_delay);break;
    case 24:mbedtls_ssl_set_mtu(&c->ssl_context,arg);break;
    case 25:*result=mbedtls_ssl_get_verify_result(&c->ssl_context);return true;
    }
    *result=ret;return true;
}

bool ff_vive_mbed_blocking(uint64_t ref,uint64_t initial)
{
    MbedOp *op=(MbedOp *)(uintptr_t)ref;
    URLContext *child=mbed_socket(op->h->priv_data);
    child->flags=(child->flags&~AVIO_FLAG_NONBLOCK)|(initial?0:op->h->flags&AVIO_FLAG_NONBLOCK);
    return true;
}

bool ff_vive_mbed_handshake_once(uint64_t ref,uint64_t *raw,uint64_t *retry)
{
    TLSContext *c=((MbedOp *)(uintptr_t)ref)->h->priv_data;
    int ret=mbedtls_ssl_handshake(&c->ssl_context);
    *raw=ret;*retry=ret==MBEDTLS_ERR_SSL_WANT_READ||ret==MBEDTLS_ERR_SSL_WANT_WRITE;
    return true;
}

bool ff_vive_mbed_read_closed(uint64_t ref)
{
    ((TLSContext *)((MbedOp *)(uintptr_t)ref)->h->priv_data)->read_eof=1;
    return true;
}

bool ff_vive_mbed_transfer(uint64_t ref,uint64_t writing,uint64_t *raw,uint64_t *kind)
{
    MbedOp *op=(MbedOp *)(uintptr_t)ref;TLSContext *c=op->h->priv_data;
    int ret=writing?mbedtls_ssl_write(&c->ssl_context,op->write,op->size):mbedtls_ssl_read(&c->ssl_context,op->read,op->size);
    switch (ret) {
    case MBEDTLS_ERR_SSL_WANT_READ:case MBEDTLS_ERR_SSL_WANT_WRITE:
#ifdef MBEDTLS_ERR_SSL_RECEIVED_NEW_SESSION_TICKET
    case MBEDTLS_ERR_SSL_RECEIVED_NEW_SESSION_TICKET:
#endif
        *kind=1;break;
    case MBEDTLS_ERR_NET_SEND_FAILED:case MBEDTLS_ERR_NET_RECV_FAILED:*kind=2;break;
    case MBEDTLS_ERR_NET_CONN_RESET:case MBEDTLS_ERR_SSL_PEER_CLOSE_NOTIFY:*kind=3;break;
    default:*kind=0;
    }
    *raw=ret;return true;
}

bool ff_vive_mbed_io_notice(uint64_t ref,uint64_t writing,uint64_t raw,uint64_t kind)
{
    URLContext *h=((MbedOp *)(uintptr_t)ref)->h;
    const char *name=writing?"mbedtls_ssl_write":"mbedtls_ssl_read";
    if (kind==3) av_log(h,AV_LOG_WARNING,"%s reported connection reset by peer\n",name);
    else av_log(h,AV_LOG_ERROR,"%s returned -0x%x\n",name,-(unsigned)raw);
    return true;
}

bool ff_vive_mbed_release(uint64_t ref,uint64_t transport)
{
    TLSContext *c=((MbedOp *)(uintptr_t)ref)->h->priv_data;
    if (transport) {
        ffurl_closep(c->tls_shared.is_dtls?&c->tls_shared.udp:&c->tls_shared.tcp);
        return true;
    }
    mbedtls_ssl_close_notify(&c->ssl_context);mbedtls_pk_free(&c->priv_key);
    mbedtls_x509_crt_free(&c->ca_cert);mbedtls_x509_crt_free(&c->own_cert);
    mbedtls_ssl_free(&c->ssl_context);mbedtls_ssl_config_free(&c->ssl_config);
    mbedtls_ctr_drbg_free(&c->ctr_drbg_context);mbedtls_entropy_free(&c->entropy_context);
    return true;
}

static int tls_close(URLContext *h)
{
    MbedOp op={.h=h};
    return vive_url_mbed_close((uintptr_t)&op,((TLSContext *)h->priv_data)->tls_shared.external_sock)?0:AVERROR_BUG;
}

static int tls_handshake(URLContext *h)
{
    MbedOp op={.h=h};uint64_t status;
    return vive_url_mbed_handshake((uintptr_t)&op,&status)?(int)status:AVERROR_BUG;
}

static int tls_open(URLContext *h,const char *uri,int flags,AVDictionary **options)
{
    char pem[4096];
    MbedOp op={.h=h,.uri=uri,.options=options,.pem=pem};uint64_t status;
    return vive_url_mbed_open((uintptr_t)&op,((TLSContext *)h->priv_data)->tls_shared.external_sock,AVERROR(EIO),&status)?(int)status:AVERROR_BUG;
}

static int dtls_open(URLContext *h,const char *uri,int flags,AVDictionary **options)
{
    ((TLSContext *)h->priv_data)->tls_shared.is_dtls=1;
    return tls_open(h,uri,flags,options);
}

static int tls_read(URLContext *h,uint8_t *buf,int size)
{
    MbedOp op={.h=h,.read=buf,.size=size};uint64_t status;
    return vive_url_mbed_io((uintptr_t)&op,0,((TLSContext *)h->priv_data)->read_eof,AVERROR(EAGAIN),AVERROR_EOF,AVERROR(EIO),&status)?(int)status:AVERROR_BUG;
}

static int tls_write(URLContext *h,const uint8_t *buf,int size)
{
    MbedOp op={.h=h,.write=buf,.size=size};uint64_t status;
    return vive_url_mbed_io((uintptr_t)&op,1,0,AVERROR(EAGAIN),AVERROR_EOF,AVERROR(EIO),&status)?(int)status:AVERROR_BUG;
}

static int tls_get_file_handle(URLContext *h) { return ffurl_get_file_handle(mbed_socket(h->priv_data)); }
static int tls_get_short_seek(URLContext *h) { return ffurl_get_short_seek(mbed_socket(h->priv_data)); }
