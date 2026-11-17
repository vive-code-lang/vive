/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_sch_parameters(uint64_t ref, uint64_t *listen, uint64_t *datagram, uint64_t *mtu)
{
    TLSShared *s = &sch_ctx(ref)->tls_shared;
    *listen = s->listen; *datagram = s->is_dtls; *mtu = s->mtu;
    return true;
}

bool ff_vive_sch_flags(uint64_t ref, uint64_t listen, uint64_t datagram)
{
    TLSContext *c = sch_ctx(ref);
    c->request_flags = listen ? ASC_REQ_SEQUENCE_DETECT | ASC_REQ_REPLAY_DETECT | ASC_REQ_CONFIDENTIALITY |
                                ASC_REQ_ALLOCATE_MEMORY | (datagram ? ASC_REQ_DATAGRAM : ASC_REQ_STREAM)
                              : ISC_REQ_SEQUENCE_DETECT | ISC_REQ_REPLAY_DETECT | ISC_REQ_CONFIDENTIALITY |
                                ISC_REQ_ALLOCATE_MEMORY | (datagram ? ISC_REQ_DATAGRAM : ISC_REQ_STREAM);
    return true;
}

bool ff_vive_sch_first(uint64_t ref, uint64_t *rc, uint64_t *bytes)
{
    SchannelCall *job=sch_job(ref); TLSContext *c=sch_ctx(ref); SecBufferDesc desc;
    init_sec_buffer(&job->out[0],SECBUFFER_EMPTY,NULL,0);
    init_sec_buffer_desc(&desc,job->out,1);
    SECURITY_STATUS status=InitializeSecurityContext(&c->cred_handle,NULL,c->tls_shared.host,c->request_flags,
                         0,0,NULL,0,&c->ctxt_handle,&desc,&c->context_flags,&c->ctxt_timestamp);
    *rc=status==SEC_I_CONTINUE_NEEDED ? 0 : status==SEC_E_OK ? UINT64_MAX : (uint64_t)status; *bytes=job->out[0].cbBuffer;
    return true;
}

bool ff_vive_sch_first_send(uint64_t ref,uint64_t *rc)
{
    SecBuffer *out=&sch_job(ref)->out[0];
    *rc=ffurl_write(sch_sock(sch_ctx(ref)),out->pvBuffer,out->cbBuffer);
    return true;
}

bool ff_vive_sch_first_release(uint64_t ref)
{
    SecBuffer *out=&sch_job(ref)->out[0];
    if(out->pvBuffer) FreeContextBuffer(out->pvBuffer);
    out->pvBuffer=NULL; return true;
}

bool ff_vive_sch_context_ready(uint64_t ref,uint64_t value) { sch_ctx(ref)->have_context=value; return true; }
bool ff_vive_sch_context_delete(uint64_t ref) { DeleteSecurityContext(&sch_ctx(ref)->ctxt_handle); return true; }

bool ff_vive_sch_socket_peer(uint64_t ref,uint64_t listen,uint64_t *rc)
{
    SchannelCall *job=sch_job(ref); URLContext *io=sch_sock(sch_ctx(ref)); *rc=0;
    if(!job->peer_len) {
        ff_udp_get_last_recv_addr(io,&job->peer,&job->peer_len);
        if(listen) {
            int result=ff_udp_set_remote_addr(io,(struct sockaddr *)&job->peer,job->peer_len,1);
            if(result<0) av_log(job->h,AV_LOG_ERROR,"Failed connecting udp context\n");
            else av_log(job->h,AV_LOG_TRACE,"Set UDP remote addr on UDP socket, now 'connected'\n");
            *rc=result;
        }
    }
    return true;
}

bool ff_vive_sch_step(uint64_t ref,uint64_t *kind,uint64_t *code,uint64_t *extra)
{
    SchannelCall *job=sch_job(ref); TLSContext *c=sch_ctx(ref); TLSShared *s=&c->tls_shared;
    SecBufferDesc input,output; SecBuffer *in=job->in,*out=job->out;
    init_sec_buffer(in,SECBUFFER_TOKEN,av_memdup(c->enc_buf,c->enc_buf_offset),c->enc_buf_offset);
    if(!in[0].pvBuffer) {
        av_log(job->h,AV_LOG_ERROR,"Failed to allocate input buffer\n");
        *kind=6; *code=0; *extra=0; return true;
    }
    init_sec_buffer(in+1,SECBUFFER_EMPTY,NULL,0);
    if(s->listen && s->is_dtls) init_sec_buffer(in+2,SECBUFFER_EXTRA,&job->peer,job->peer_len);
    init_sec_buffer_desc(&input,in,s->listen && s->is_dtls?3:2);
    init_sec_buffer(out,SECBUFFER_TOKEN,NULL,0);
    init_sec_buffer(out+1,SECBUFFER_ALERT,NULL,0);
    init_sec_buffer(out+2,SECBUFFER_EMPTY,NULL,0);
    init_sec_buffer_desc(&output,out,3);
    SECURITY_STATUS status=s->listen
        ? AcceptSecurityContext(&c->cred_handle,c->have_context?&c->ctxt_handle:NULL,&input,c->request_flags,0,
                                &c->ctxt_handle,&output,&c->context_flags,&c->ctxt_timestamp)
        : InitializeSecurityContext(&c->cred_handle,c->have_context?&c->ctxt_handle:NULL,s->host,c->request_flags,
                                    0,0,&input,0,&c->ctxt_handle,&output,&c->context_flags,&c->ctxt_timestamp);
    av_freep(&in[0].pvBuffer);
    *code=status;
    *extra=in[1].BufferType==SECBUFFER_EXTRA ? in[1].cbBuffer : 0;
    switch(status) {
    case SEC_E_OK: *kind=0; break;
    case SEC_E_INCOMPLETE_MESSAGE: *kind=1; break;
    case SEC_I_INCOMPLETE_CREDENTIALS: *kind=2; break;
    case SEC_I_CONTINUE_NEEDED: *kind=3; break;
#ifdef SEC_I_MESSAGE_FRAGMENT
    case SEC_I_MESSAGE_FRAGMENT: *kind=4; break;
#endif
    case SEC_E_WRONG_PRINCIPAL: *kind=5; break;
    default: *kind=7; break;
    }
    return true;
}

bool ff_vive_sch_supplied(uint64_t ref,uint64_t *already)
{
    *already=sch_ctx(ref)->request_flags & ISC_REQ_USE_SUPPLIED_CREDS; return true;
}

bool ff_vive_sch_use_supplied(uint64_t ref)
{
    sch_ctx(ref)->request_flags |= ISC_REQ_USE_SUPPLIED_CREDS; return true;
}

bool ff_vive_sch_tokens_free(uint64_t ref)
{
    SecBuffer *out=sch_job(ref)->out;
    for(int i=0;i<3;i++) {
        if(out[i].pvBuffer) FreeContextBuffer(out[i].pvBuffer);
        out[i].pvBuffer=NULL;
    }
    return true;
}

bool ff_vive_sch_tokens(uint64_t ref,uint64_t *rc)
{
    SchannelCall *job=sch_job(ref); SecBuffer *out=job->out; *rc=0;
    for(int i=0;i<3;i++) {
        if(out[i].BufferType==SECBUFFER_TOKEN && out[i].cbBuffer) {
            int n=ffurl_write(sch_sock(sch_ctx(ref)),out[i].pvBuffer,out[i].cbBuffer);
            if(n<0 || (ULONG)n!=out[i].cbBuffer) {
                av_log(job->h,AV_LOG_VERBOSE,"Failed to send handshake data\n"); *rc=AVERROR(EIO);
                return true;
            }
        }
        if(out[i].pvBuffer) FreeContextBuffer(out[i].pvBuffer);
        out[i].pvBuffer=NULL;
    }
    return true;
}

bool ff_vive_sch_mtu(uint64_t ref,uint64_t mtu,uint64_t *rc)
{
    *rc=0;
#if CONFIG_DTLS_PROTOCOL
    ULONG value=mtu;
    *rc=SetContextAttributes(&sch_ctx(ref)->ctxt_handle,SECPKG_ATTR_DTLS_MTU,&value,sizeof(value));
    if(*rc) av_log(sch_job(ref)->h,AV_LOG_ERROR,"Failed setting DTLS MTU to %d.\n",(int)value);
#endif
    return true;
}

bool ff_vive_sch_connect_state(uint64_t ref,uint64_t value) { sch_ctx(ref)->connected=value; return true; }
bool ff_vive_sch_growth(uint64_t ref,uint64_t *initial,uint64_t *reserve)
{
    *initial=SCHANNEL_INITIAL_BUFFER_SIZE; *reserve=SCHANNEL_FREE_BUFFER_SIZE; return true;
}
