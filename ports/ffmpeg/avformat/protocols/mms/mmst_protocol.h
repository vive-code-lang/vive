/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_mms.h>
typedef struct MMSTOp {
    URLContext *h;
    MMSTContext *c;
    uint8_t *dst;
    int size;
} MMSTOp;

bool ff_vive_mmst_stream(uint64_t ref,uint64_t i,uint64_t *id)
{
    *id=((MMSTOp *)(uintptr_t)ref)->c->mms.streams[i].id;
    return true;
}

bool ff_vive_mmst_send_wire(uint64_t ref,const uint8_t *data,size_t size,uint64_t *n)
{
    *n=ffurl_write(((MMSTOp *)(uintptr_t)ref)->c->mms.mms_hd,data,(int)size);
    return true;
}

bool ff_vive_mmst_utf_error(uint64_t ref)
{
    av_log(NULL,AV_LOG_ERROR,"Invalid UTF8 sequence in avio_put_str16le\n");
    return true;
}

bool ff_vive_mmst_send_error(uint64_t ref,uint64_t wanted,uint64_t got)
{
    MMSContext *m=&((MMSTOp *)(uintptr_t)ref)->c->mms;
    av_log(m->mms_hd,AV_LOG_ERROR,"Failed to write data of length %d: %d (%s)\n",(int)wanted,(int)got,
           (int)got<0 ? strerror(AVUNERROR((int)got)) : "The server closed the connection");
    return true;
}

bool ff_vive_mmst_read_wire(uint64_t ref,uint8_t *dst,size_t size,uint64_t *got)
{
    *got=ffurl_read_complete(((MMSTOp *)(uintptr_t)ref)->c->mms.mms_hd,dst,(int)size);
    return true;
}

bool ff_vive_mmst_issue(uint64_t ref,uint64_t command,uint64_t *status)
{
    MMSTContext *c=((MMSTOp *)(uintptr_t)ref)->c;
    /* The pathname is 256 UTF-8 bytes. Its UTF-16 form, 56-byte command
     * prefix, terminator and alignment can exceed the stream-selection buffer. */
    uint8_t wire[FFMAX(sizeof(c->mms.out_buffer), 56 + 2 * sizeof(c->path) + 8)];
    unsigned seq = (unsigned)c->outgoing_packet_seq;
    c->outgoing_packet_seq=(int)(seq+1);
    if (command==7) c->packet_id++;
    return vive_url_mmst_send(ref,(uint8_t *)c->host,strlen(c->host),(uint8_t *)c->path,strlen(c->path),wire,sizeof(wire),
                              command,seq,c->packet_id,c->mms.stream_num,AVERROR(EINVAL),AVERROR(EIO),status);
}

bool ff_vive_mmst_ids(uint64_t ref,uint64_t *header,uint64_t *media,uint64_t *parsed,uint64_t *packet)
{
    MMSTContext *c=((MMSTOp *)(uintptr_t)ref)->c;
    *header=c->header_packet_id;*media=c->packet_id;*parsed=c->mms.header_parsed;*packet=c->mms.asf_packet_len;
    return true;
}

bool ff_vive_mmst_state(uint64_t ref,uint64_t *streams,uint64_t *offset,uint64_t *size,
                        uint64_t *remaining,uint64_t *connected)
{
    MMSContext *m=&((MMSTOp *)(uintptr_t)ref)->c->mms;
    *streams=m->stream_num;*offset=m->asf_header_read_size;*size=m->asf_header_size;
    *remaining=m->remaining_in_len;*connected=m->mms_hd!=NULL;
    return true;
}

bool ff_vive_mmst_publish(uint64_t ref,uint64_t n)
{
    MMSContext *m=&((MMSTOp *)(uintptr_t)ref)->c->mms;
    m->read_in_ptr=m->in_buffer;
    m->remaining_in_len=(int)n;
    return true;
}

bool ff_vive_mmst_seq(uint64_t ref,uint64_t seq) { ((MMSTOp *)(uintptr_t)ref)->c->incoming_packet_seq=(int)seq;return true; }
bool ff_vive_mmst_flags(uint64_t ref,uint64_t f) { ((MMSTOp *)(uintptr_t)ref)->c->incoming_flags=(int)f;return true; }
bool ff_vive_mmst_get_flags(uint64_t ref,uint64_t *f) { *f=((MMSTOp *)(uintptr_t)ref)->c->incoming_flags;return true; }
bool ff_vive_mmst_header_id(uint64_t ref,uint64_t id) { ((MMSTOp *)(uintptr_t)ref)->c->header_packet_id=(unsigned)id;return true; }

bool ff_vive_mmst_collect(uint64_t ref,const uint8_t *src,size_t size,uint64_t *status)
{
    MMSContext *m=&((MMSTOp *)(uintptr_t)ref)->c->mms;
    size_t old=m->asf_header_size;
    if (size > INT_MAX-old) {
        av_freep(&m->asf_header);
        m->asf_header_size=0;
        *status=AVERROR(ENOMEM);
        return true;
    }
    int ret=av_reallocp(&m->asf_header, old+size);
    if (ret<0) m->asf_header_size=0;
    else {
        uint64_t n,next,empty;
        if (!vive_url_mms_copy(src,size,0,m->asf_header+old,size,&n,&next,&empty)) return false;
        m->asf_header_size=(int)(old+n);
    }
    *status=ret;
    return true;
}

bool ff_vive_mmst_notice(uint64_t ref,uint64_t event,uint64_t a,uint64_t b)
{
    MMSTOp *op=(MMSTOp *)(uintptr_t)ref;
    URLContext *h=op->c->mms.mms_hd;
    const char *closed="The server closed the connection";
    switch (event) {
    case 0: av_log(h,AV_LOG_ERROR,"Error reading packet header: %d (%s)\n",(int)a,strerror(AVUNERROR((int)a)));break;
    case 1: av_log(h,AV_LOG_ERROR,"%s\n",closed);break;
    case 2: av_log(h,AV_LOG_ERROR,"Reading command packet length failed: %d (%s)\n",(int)a,(int)a<0?strerror(AVUNERROR((int)a)):closed);break;
    case 3: av_log(h,AV_LOG_ERROR,"Incoming packet length %d exceeds bufsize %zu\n",(int)a,(size_t)b);break;
    case 4: av_log(h,AV_LOG_ERROR,"Reading pkt data (length=%d) failed: %d (%s)\n",(int)a,(int)b,(int)b<0?strerror(AVUNERROR((int)b)):closed);break;
    case 5: av_log(h,AV_LOG_ERROR,"Server sent a message with packet type 0x%x and error status code 0x%08x\n",(int)a,(unsigned)b);break;
    case 6: av_log(h,AV_LOG_TRACE,"Stream changing!\nChanged header prefix to 0x%x",(unsigned)a);break;
    case 7: av_log(h,AV_LOG_ERROR,"Data length %d is invalid or too large (max=%zu)\n",(int)a,(size_t)b);break;
    case 8: av_log(h,AV_LOG_ERROR,"Failed to read packet data of size %d: %d (%s)\n",(int)a,(int)b,(int)b<0?strerror(AVUNERROR((int)b)):closed);break;
    case 9: av_log(h,AV_LOG_TRACE,"packet id type %d is old.",(int)a);break;
    case 10: av_log(NULL,AV_LOG_TRACE,"Send Packet error before expecting recv packet %d\n",(int)a);break;
    case 11: av_log(NULL,AV_LOG_ERROR,"Corrupt stream (unexpected packet type 0x%x, expected 0x%x)\n",(unsigned)a,(unsigned)b);break;
    case 12: av_log(op->h,AV_LOG_ERROR,"The server does not support MMST (try MMSH or RTSP)\n");break;
    case 13: av_log(op->h,AV_LOG_TRACE,"asf header parsed failed!\n");break;
    case 14: av_log(op->h,AV_LOG_TRACE,"Leaving open (success)\n");break;
    case 15: av_log(h,AV_LOG_TRACE,"Leaving open (failure: %d)\n",(int)a);break;
    case 16: av_log(op->h,AV_LOG_TRACE,"read packet error!\n");break;
    case 17: av_log(op->h,AV_LOG_ERROR,"Incoming pktlen %d is larger than ASF pktsize %d\n",(int)a,(int)b);break;
    case 18: av_log(op->h,AV_LOG_TRACE,"Read ASF media packet size is zero!\n");break;
    }
    return true;
}

bool ff_vive_mmst_error(uint64_t ref,uint64_t kind,uint64_t *status)
{
    static const int codes[]={AVERROR(EIO),AVERROR_INVALIDDATA,AVERROR(EINVAL),AVERROR_EOF};
    *status=codes[kind];
    return true;
}

bool ff_vive_mmst_copy(uint64_t ref,uint64_t header,uint64_t *got)
{
    MMSTOp *op=(MMSTOp *)(uintptr_t)ref;
    *got=header?ff_mms_read_header(&op->c->mms,op->dst,op->size):ff_mms_read_data(&op->c->mms,op->dst,op->size);
    return true;
}

bool ff_vive_mmst_connect(uint64_t ref,uint64_t port,uint64_t *status)
{
    MMSTOp *op=(MMSTOp *)(uintptr_t)ref;
    char url[256];
    ff_url_join(url,sizeof(url),"tcp",NULL,op->c->host,(int)port,NULL);
    *status=ffurl_open_whitelist(&op->c->mms.mms_hd,url,AVIO_FLAG_READ_WRITE,&op->h->interrupt_callback,NULL,
                                 op->h->protocol_whitelist,op->h->protocol_blacklist,op->h);
    return true;
}

bool ff_vive_mmst_initialize(uint64_t ref,uint64_t media,uint64_t header)
{
    MMSTContext *c=((MMSTOp *)(uintptr_t)ref)->c;
    c->packet_id=(int)media;
    c->header_packet_id=(unsigned)header;
    return true;
}

bool ff_vive_mmst_parse(uint64_t ref,uint64_t *status)
{
    *status=ff_mms_asf_header_parser(&((MMSTOp *)(uintptr_t)ref)->c->mms);
    return true;
}

bool ff_vive_mmst_mark(uint64_t ref) { ((MMSTOp *)(uintptr_t)ref)->c->mms.header_parsed=1;return true; }

bool ff_vive_mmst_free(uint64_t ref)
{
    MMSContext *m=&((MMSTOp *)(uintptr_t)ref)->c->mms;
    ffurl_closep(&m->mms_hd);
    av_freep(&m->streams);
    av_freep(&m->asf_header);
    return true;
}

static int mms_open(URLContext *h,const char *uri,int flags)
{
    MMSTOp op={.h=h,.c=h->priv_data};
    int port;
    uint64_t status;
    h->is_streamed=1;
    av_url_split(NULL,0,NULL,0,op.c->host,sizeof(op.c->host),&port,op.c->path,sizeof(op.c->path),uri);
    return vive_url_mmst_open((uintptr_t)&op,op.c->mms.in_buffer,sizeof(op.c->mms.in_buffer),port,&status)?(int)status:AVERROR_BUG;
}

static int mms_read(URLContext *h,uint8_t *dst,int size)
{
    MMSTOp op={.h=h,.c=h->priv_data,.dst=dst,.size=size};
    uint64_t status;
    return vive_url_mmst_read((uintptr_t)&op,op.c->mms.in_buffer,sizeof(op.c->mms.in_buffer),size,&status)?(int)status:AVERROR_BUG;
}

static int mms_close(URLContext *h)
{
    MMSTOp op={.h=h,.c=h->priv_data};
    return vive_url_mmst_close((uintptr_t)&op)?0:AVERROR_BUG;
}
