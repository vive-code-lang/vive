/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_mms.h>

typedef struct MMSHRequest {
    char host[128], path[256], target[256], headers[1024];
} MMSHRequest;
typedef struct MMSHOp {
    URLContext *h;
    MMSHContext *c, *original, *trial;
    MMSHRequest *request;
    const char *uri;
    uint8_t *dst;
    int size;
} MMSHOp;

static int mmsh_open_internal(URLContext *h, const char *uri, uint32_t timestamp);

bool ff_vive_mmsh_wire(uint64_t ref, uint8_t *dst, size_t size, uint64_t *actual)
{
    *actual = ffurl_read_complete(((MMSHOp *)(uintptr_t)ref)->c->mms.mms_hd, dst, (int)size);
    return true;
}

bool ff_vive_mmsh_state(uint64_t ref, uint64_t *parsed, uint64_t *len, uint64_t *present,
                        uint64_t *offset, uint64_t *packet, uint64_t *remaining, uint64_t *streams)
{
    MMSContext *m = &((MMSHOp *)(uintptr_t)ref)->c->mms;
    *parsed=m->header_parsed; *len=m->asf_header_size; *present=m->asf_header!=NULL; *offset=m->asf_header_read_size;
    *packet=m->asf_packet_len; *remaining=m->remaining_in_len; *streams=m->stream_num;
    return true;
}

bool ff_vive_mmsh_sequence(uint64_t ref,uint64_t seq)
{
    ((MMSHOp *)(uintptr_t)ref)->c->chunk_seq = (int)seq;
    return true;
}

bool ff_vive_mmsh_new_header(uint64_t ref, uint64_t size)
{
    MMSContext *m = &((MMSHOp *)(uintptr_t)ref)->c->mms;
    uint8_t *new_header = av_mallocz(size);
    if (!new_header) return false;
    av_freep(&m->asf_header);
    m->asf_header = new_header;
    m->asf_header_size = (int)size;
    return true;
}

bool ff_vive_mmsh_header_bytes(uint64_t ref,uint64_t size,uint64_t *actual)
{
    MMSContext *m = &((MMSHOp *)(uintptr_t)ref)->c->mms;
    *actual = ffurl_read_complete(m->mms_hd,m->asf_header,(int)size);
    return true;
}

bool ff_vive_mmsh_length(uint64_t ref,uint64_t size)
{
    ((MMSHOp *)(uintptr_t)ref)->c->mms.asf_header_size=(int)size;
    return true;
}

bool ff_vive_mmsh_parse(uint64_t ref,uint64_t *status)
{
    *status=ff_mms_asf_header_parser(&((MMSHOp *)(uintptr_t)ref)->c->mms);
    return true;
}

bool ff_vive_mmsh_mark(uint64_t ref,uint64_t parsed)
{
    ((MMSHOp *)(uintptr_t)ref)->c->mms.header_parsed=(int)parsed;
    return true;
}

bool ff_vive_mmsh_packet(uint64_t ref,uint64_t size)
{
    MMSContext *m = &((MMSHOp *)(uintptr_t)ref)->c->mms;
    m->read_in_ptr=m->in_buffer;
    m->remaining_in_len=(int)size;
    return true;
}

bool ff_vive_mmsh_copy(uint64_t ref,uint64_t header,uint64_t *result)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    *result = header ? ff_mms_read_header(&op->c->mms,op->dst,op->size) : ff_mms_read_data(&op->c->mms,op->dst,op->size);
    return true;
}

bool ff_vive_mmsh_stream(uint64_t ref,uint64_t i,uint64_t *id)
{
    *id=((MMSHOp *)(uintptr_t)ref)->c->mms.streams[i].id;
    return true;
}

bool ff_vive_mmsh_log(uint64_t ref,uint64_t event,uint64_t a,uint64_t b)
{
    switch (event) {
    case 0: av_log(NULL,AV_LOG_ERROR,"Read data packet header failed!\n"); break;
    case 1: av_log(NULL,AV_LOG_ERROR,"Strange chunk type %d\n",(int)a); break;
    case 2: av_log(NULL,AV_LOG_ERROR,"Read ext header failed!\n"); break;
    case 3: av_log(NULL,AV_LOG_ERROR,"Data packet length %d exceeds the in_buffer size %zu\n",(int)a,(size_t)b); break;
    case 4: av_log(NULL,AV_LOG_ERROR,"Read data packet failed!\n"); break;
    case 5: av_log(NULL,AV_LOG_ERROR,"Chunk length %d exceed packet length %d\n",(int)a,(int)b); break;
    case 6: av_log(NULL,AV_LOG_TRACE,"Header len changed from %d to %d\n",(int)a,(int)b); break;
    case 7: av_log(NULL,AV_LOG_ERROR,"Asf header packet len = %d exceed the asf header buf size %d\n",(int)a,(int)b); break;
    case 8: av_log(NULL,AV_LOG_ERROR,"Recv asf header data len %d != expected len %d\n",(int)a,(int)b); break;
    case 9: av_log(NULL,AV_LOG_ERROR,"Other packet len = %d exceed the in_buffer size %zu\n",(int)a,(size_t)b); break;
    case 10: av_log(NULL,AV_LOG_ERROR,"Read other chunk type data failed!\n"); break;
    case 11: av_log(NULL,AV_LOG_ERROR,"Get http header data failed!\n"); break;
    case 12: av_log(NULL,AV_LOG_ERROR,"Stream ended!\n"); break;
    case 13: av_log(NULL,AV_LOG_ERROR,"Stream changed! Failed to get new header!\n"); break;
    case 14: av_log(NULL,AV_LOG_ERROR,"Recv other type packet %d\n",(int)a); break;
    case 15: av_log(NULL,AV_LOG_TRACE,"Data packet len = %d\n",(int)a); break;
    case 16: av_log(NULL,AV_LOG_TRACE,"Skip chunk type %d \n",(int)a); break;
    case 17: av_log(NULL,AV_LOG_TRACE,"Connection successfully open\n"); break;
    case 18: av_log(NULL,AV_LOG_TRACE,"Connection failed with error %d\n",(int)a); break;
    }
    return true;
}

bool ff_vive_mmsh_error(uint64_t ref,uint64_t kind,uint64_t *code)
{
    static const int error[] = { AVERROR(EIO), AVERROR_INVALIDDATA, AVERROR(ENOMEM) };
    *code=error[kind];
    return true;
}

bool ff_vive_mmsh_init(uint64_t ref,uint64_t *port)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    MMSHRequest *r=op->request;
    int num;
    op->c->request_seq=op->h->is_streamed=1;
    av_strlcpy(op->c->location,op->uri,sizeof(op->c->location));
    av_url_split(NULL,0,NULL,0,r->host,sizeof(r->host),&num,r->path,sizeof(r->path),op->c->location);
    *port=num;
    return true;
}

bool ff_vive_mmsh_target(uint64_t ref,uint64_t port)
{
    MMSHRequest *r=((MMSHOp *)(uintptr_t)ref)->request;
    ff_url_join(r->target,sizeof(r->target),"http",NULL,r->host,(int)port,"%s",r->path);
    return true;
}

bool ff_vive_mmsh_alloc(uint64_t ref,uint64_t *status)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    *status=ffurl_alloc(&op->c->mms.mms_hd,op->request->target,AVIO_FLAG_READ,&op->h->interrupt_callback);
    return true;
}

bool ff_vive_mmsh_headers(uint64_t ref,uint64_t port,uint64_t seq,uint64_t play,uint64_t timestamp)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    MMSHRequest *r=op->request;
    uint8_t digits[32];
    if (!vive_url_mmsh_headers(ref,(uint8_t *)r->host,strlen(r->host),(uint8_t *)r->headers,sizeof(r->headers),
                               digits,sizeof(digits),port,seq,play,op->c->mms.stream_num,timestamp)) return false;
    op->c->request_seq=(int)seq+1;
    if (play) av_log(NULL,AV_LOG_TRACE,"out_buffer is %s",r->headers);
    av_opt_set(op->c->mms.mms_hd->priv_data,"headers",r->headers,0);
    return true;
}

bool ff_vive_mmsh_whitelist(uint64_t ref)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    URLContext *child=op->c->mms.mms_hd;
    if (!child->protocol_whitelist && op->h->protocol_whitelist)
        return (child->protocol_whitelist=av_strdup(op->h->protocol_whitelist)) != NULL;
    return true;
}

bool ff_vive_mmsh_connect(uint64_t ref,uint64_t *ret)
{
    *ret=ffurl_connect(((MMSHOp *)(uintptr_t)ref)->c->mms.mms_hd,NULL);
    return true;
}

bool ff_vive_mmsh_disconnect(uint64_t ref)
{
    ffurl_closep(&((MMSHOp *)(uintptr_t)ref)->c->mms.mms_hd);
    return true;
}

static int mmsh_close(URLContext *h)
{
    MMSContext *m=&((MMSHContext *)h->priv_data)->mms;
    ffurl_closep(&m->mms_hd);
    av_freep(&m->streams);
    av_freep(&m->asf_header);
    return 0;
}

bool ff_vive_mmsh_close(uint64_t ref)
{
    mmsh_close(((MMSHOp *)(uintptr_t)ref)->h);
    return true;
}

static int mmsh_open_internal(URLContext *h,const char *uri,uint32_t timestamp)
{
    MMSHRequest request;
    MMSHOp op={.h=h,.c=h->priv_data,.uri=uri,.request=&request};
    uint8_t scratch[8];
    uint64_t ret;
    return vive_url_mmsh_open((uintptr_t)&op,scratch,sizeof(scratch),op.c->mms.in_buffer,sizeof(op.c->mms.in_buffer),
                              timestamp,&ret) ? (int)ret : AVERROR_BUG;
}

static int mmsh_open(URLContext *h,const char *uri,int flags) { return mmsh_open_internal(h,uri,0); }

static int mmsh_read(URLContext *h,uint8_t *dst,int size)
{
    MMSHOp op={.h=h,.c=h->priv_data,.dst=dst,.size=size};
    uint8_t scratch[8];
    uint64_t ret;
    return vive_url_mmsh_read((uintptr_t)&op,scratch,sizeof(scratch),op.c->mms.in_buffer,sizeof(op.c->mms.in_buffer),
                              size,&ret) ? (int)ret : AVERROR_BUG;
}

bool ff_vive_mmsh_trial(uint64_t ref)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    op->original=op->c;
    op->trial=av_mallocz(sizeof(*op->c));
    return op->trial != NULL;
}

bool ff_vive_mmsh_reopen(uint64_t ref,uint64_t timestamp,uint64_t *status)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    op->h->priv_data=op->trial;
    *status=mmsh_open_internal(op->h,(char *)op->original->location,(uint32_t)timestamp);
    return true;
}

bool ff_vive_mmsh_finish_trial(uint64_t ref,uint64_t commit)
{
    MMSHOp *op=(MMSHOp *)(uintptr_t)ref;
    op->h->priv_data=op->original;
    if (commit) {
        mmsh_close(op->h);
        op->h->priv_data=op->trial;
        av_free(op->original);
        op->trial->mms.asf_header_read_size=op->trial->mms.asf_header_size;
    } else av_free(op->trial);
    return true;
}

static int64_t mmsh_read_seek(void *opaque,int stream,int64_t timestamp,int flags)
{
    URLContext *h=opaque;
    MMSHOp op={.h=h,.c=h->priv_data};
    uint64_t ret;
    return vive_url_mmsh_time((uintptr_t)&op,timestamp,AVERROR(ENOMEM),&ret)?(int64_t)ret:AVERROR_BUG;
}

static int64_t mmsh_seek(URLContext *h,int64_t pos,int whence)
{
    MMSHContext *c=h->priv_data;
    MMSContext *m=&c->mms;
    uint64_t ret;
    return vive_url_mmsh_seek(pos,whence,m->asf_header_read_size,m->remaining_in_len,c->chunk_seq,m->asf_packet_len,
                              AVERROR(ENOSYS),&ret)?(int64_t)ret:AVERROR_BUG;
}
