/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_schannel.h>

typedef struct SchannelCall {
    URLContext *h;
    const char *uri;
    AVDictionary **options;
    uint8_t *dst;
    const uint8_t *src;
    SecBuffer in[4], out[3];
    struct sockaddr_storage peer;
    socklen_t peer_len;
    PCCERT_CONTEXT cert;
    NCRYPT_KEY_HANDLE key;
} SchannelCall;

static SchannelCall *sch_job(uint64_t ref) { return (SchannelCall *)(uintptr_t)ref; }
static TLSContext *sch_ctx(uint64_t ref) { return sch_job(ref)->h->priv_data; }
static URLContext *sch_sock(TLSContext *c) { return c->tls_shared.is_dtls ? c->tls_shared.udp : c->tls_shared.tcp; }
static int tls_handshake_loop(URLContext *, int);

bool ff_vive_sch_error(uint64_t kind, uint64_t *rc)
{
    static const int values[] = { AVERROR(EIO), AVERROR(ENOMEM), AVERROR(EAGAIN), AVERROR_UNKNOWN,
                                  AVERROR_EOF, AVERROR_EXTERNAL, AVERROR(EINVAL) };
    *rc = values[kind]; return true;
}

bool ff_vive_sch_mode(uint64_t ref, uint64_t blocking)
{
    URLContext *io = sch_sock(sch_ctx(ref));
    io->flags = (io->flags & ~AVIO_FLAG_NONBLOCK) | (blocking ? 0 : sch_job(ref)->h->flags & AVIO_FLAG_NONBLOCK);
    return true;
}

bool ff_vive_sch_queue(uint64_t ref, uint64_t *present, uint64_t *size, uint64_t *offset)
{
    TLSContext *c = sch_ctx(ref);
    *present = c->send_buf != NULL; *size = c->send_buf_size; *offset = c->send_buf_offset;
    return true;
}

bool ff_vive_sch_send(uint64_t ref, uint64_t *rc)
{
    TLSContext *c = sch_ctx(ref);
    *rc = ffurl_write(sch_sock(c), (uint8_t *)c->send_buf + c->send_buf_offset, c->send_buf_size - c->send_buf_offset);
    return true;
}

bool ff_vive_sch_sent(uint64_t ref, uint64_t n)
{
    sch_ctx(ref)->send_buf_offset += n; return true;
}

bool ff_vive_sch_clear_queue(uint64_t ref)
{
    TLSContext *c = sch_ctx(ref);
    av_freep(&c->send_buf);
    c->send_buf_size = c->send_buf_offset = 0; return true;
}

bool ff_vive_sch_notice(uint64_t ref, uint64_t kind, uint64_t code)
{
    static const char *const messages[] = {
        "Writing encrypted data to socket failed\n", "Encrypting data failed\n", "Unable to read from socket\n",
        "Unable to decrypt message (error 0x%x)\n", "Cannot renegotiate, encrypted data buffer not empty\n",
        "Re-negotiating security context\n", "Failed to read handshake response\n", "Client certificate has been requested, ignoring\n",
        "SNI or certificate check failed\n", "Creating security context failed (0x%x)\n",
        "Unable to create initial security context (0x%x)\n", "Failed to send initial handshake data\n",
        "No server certificate provided, using self-signed\n", "Unable to acquire security credentials (0x%x)\n",
        "ApplyControlToken failed\n", "Failed to send close message\n"
    };
    av_log(sch_job(ref)->h, (kind == 5 || kind == 7 || kind == 12) ? AV_LOG_VERBOSE : AV_LOG_ERROR, messages[kind], (unsigned)code);
    return true;
}

bool ff_vive_sch_sizes(uint64_t ref, uint64_t *maximum, uint64_t *header, uint64_t *trailer)
{
    TLSContext *c = sch_ctx(ref);
    *maximum = c->sizes.cbMaximumMessage; *header = c->sizes.cbHeader; *trailer = c->sizes.cbTrailer;
    return true;
}

bool ff_vive_sch_refresh_sizes(uint64_t ref, uint64_t *rc)
{
    TLSContext *c = sch_ctx(ref);
    *rc = QueryContextAttributes(&c->ctxt_handle, SECPKG_ATTR_STREAM_SIZES, &c->sizes);
    return true;
}

bool ff_vive_sch_send_alloc(uint64_t ref, uint64_t size)
{
    TLSContext *c = sch_ctx(ref);
    c->send_buf_size = size; c->send_buf = av_malloc(size);
    return c->send_buf != NULL;
}

bool ff_vive_sch_encrypt(uint64_t ref, uint64_t n, uint64_t *kind, uint64_t *rc, uint64_t *used, uint64_t *plain)
{
    SchannelCall *job = sch_job(ref); TLSContext *c = sch_ctx(ref);
    SecBuffer buf[4]; SecBufferDesc desc;
    init_sec_buffer(&buf[0], SECBUFFER_STREAM_HEADER, c->send_buf, c->sizes.cbHeader);
    init_sec_buffer(&buf[1], SECBUFFER_DATA, c->send_buf+c->sizes.cbHeader, n);
    init_sec_buffer(&buf[2], SECBUFFER_STREAM_TRAILER, c->send_buf+c->sizes.cbHeader+n, c->sizes.cbTrailer);
    init_sec_buffer(&buf[3], SECBUFFER_EMPTY, NULL, 0); init_sec_buffer_desc(&desc,buf,4);
    memcpy(buf[1].pvBuffer, job->src, n);
    SECURITY_STATUS s = EncryptMessage(&c->ctxt_handle,0,&desc,0);
    *kind = s == SEC_E_OK ? 0 : s == SEC_E_INSUFFICIENT_MEMORY ? 1 : 2; *rc = s;
    *used = buf[0].cbBuffer + buf[1].cbBuffer + buf[2].cbBuffer; *plain = buf[1].cbBuffer;
    return true;
}

bool ff_vive_sch_publish(uint64_t ref, uint64_t n)
{
    TLSContext *c = sch_ctx(ref); c->send_buf_offset = 0; c->send_buf_size = n; return true;
}

bool ff_vive_sch_buffer(uint64_t ref, uint64_t plain, uint64_t *capacity, uint64_t *offset)
{
    TLSContext *c = sch_ctx(ref);
    *capacity = plain ? c->dec_buf_size : c->enc_buf_size;
    *offset = plain ? c->dec_buf_offset : c->enc_buf_offset; return true;
}

bool ff_vive_sch_resize(uint64_t ref, uint64_t plain, uint64_t capacity, uint64_t clear, uint64_t *rc)
{
    TLSContext *c = sch_ctx(ref);
    int *size = plain ? &c->dec_buf_size : &c->enc_buf_size;
    int *used = plain ? &c->dec_buf_offset : &c->enc_buf_offset;
    int status = av_reallocp(plain ? &c->dec_buf : &c->enc_buf, capacity);
    *size = status < 0 ? 0 : capacity;
    if (status < 0 && clear) *used = 0;
    *rc = status; return true;
}

bool ff_vive_sch_read_wire(uint64_t ref, uint64_t *rc)
{
    TLSContext *c = sch_ctx(ref);
    *rc = ffurl_read(sch_sock(c), c->enc_buf+c->enc_buf_offset, c->enc_buf_size-c->enc_buf_offset); return true;
}

bool ff_vive_sch_received(uint64_t ref, uint64_t n) { sch_ctx(ref)->enc_buf_offset += n; return true; }

bool ff_vive_sch_connection(uint64_t ref, uint64_t *closed, uint64_t *notify)
{
    TLSContext *c = sch_ctx(ref); *closed = c->connection_closed; *notify = c->sspi_close_notify; return true;
}

bool ff_vive_sch_closed(uint64_t ref, uint64_t notify)
{
    TLSContext *c = sch_ctx(ref);
    if (notify) {
        c->sspi_close_notify = 1;
        if (!c->connection_closed) av_log(sch_job(ref)->h, AV_LOG_VERBOSE, "Server closed the connection\n");
    }
    c->connection_closed = 1; return true;
}

bool ff_vive_sch_decrypt(uint64_t ref, uint64_t *kind, uint64_t *rc, uint64_t *plain, uint64_t *extra)
{
    SchannelCall *job = sch_job(ref); TLSContext *c = sch_ctx(ref); SecBufferDesc desc;
    init_sec_buffer(&job->in[0],SECBUFFER_DATA,c->enc_buf,c->enc_buf_offset);
    for (int i=1;i<4;i++) init_sec_buffer(&job->in[i],SECBUFFER_EMPTY,NULL,0);
    init_sec_buffer_desc(&desc,job->in,4);
    SECURITY_STATUS status = DecryptMessage(&c->ctxt_handle,&desc,0,NULL);
    *kind = status == SEC_E_OK ? 0 : status == SEC_I_RENEGOTIATE ? 1 :
            status == SEC_I_CONTEXT_EXPIRED ? 2 : status == SEC_E_INCOMPLETE_MESSAGE ? 3 : 4;
    *rc = status;
    *plain = job->in[1].BufferType == SECBUFFER_DATA ? (uint64_t)job->in[1].cbBuffer : UINT64_MAX;
    *extra = job->in[3].BufferType == SECBUFFER_EXTRA ? job->in[3].cbBuffer : 0;
    return true;
}

bool ff_vive_sch_append(uint64_t ref, uint64_t n)
{
    TLSContext *c=sch_ctx(ref);
    if(n) memcpy(c->dec_buf+c->dec_buf_offset,sch_job(ref)->in[1].pvBuffer,n);
    c->dec_buf_offset += n; return true;
}

bool ff_vive_sch_keep(uint64_t ref, uint64_t n)
{
    TLSContext *c=sch_ctx(ref);
    if(n < (unsigned)c->enc_buf_offset) {
        if(n) memmove(c->enc_buf,c->enc_buf+c->enc_buf_offset-n,n);
        c->enc_buf_offset=n;
    }
    return true;
}

bool ff_vive_sch_deliver(uint64_t ref, uint64_t n)
{
    TLSContext *c=sch_ctx(ref);
    memcpy(sch_job(ref)->dst,c->dec_buf,n); c->dec_buf_offset -= n;
    memmove(c->dec_buf,c->dec_buf+n,c->dec_buf_offset); return true;
}

bool ff_vive_sch_renegotiate(uint64_t ref, uint64_t *rc)
{
    *rc = tls_handshake_loop(sch_job(ref)->h,0); return true;
}
