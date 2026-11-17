/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_zmq.h>

typedef struct ZMQOp {
    URLContext *h;
    ZMQContext *s;
    const char *uri;
    uint8_t *out;
    const uint8_t *in;
    int size;
} ZMQOp;

bool ff_vive_zmq_create(uint64_t ref,uint64_t object)
{
    ZMQContext *s=((ZMQOp *)(uintptr_t)ref)->s;
    if (object==0) return (s->context=zmq_ctx_new())!=NULL;
    void **target=object==1?&s->publish:&s->subscribe;
    return (*target=zmq_socket(s->context,object==1?ZMQ_PUB:ZMQ_SUB))!=NULL;
}

bool ff_vive_zmq_attach(uint64_t ref,uint64_t kind,uint64_t offset)
{
    ZMQOp *op=(ZMQOp *)(uintptr_t)ref;
    switch (kind) {
    case 0:return zmq_bind(op->s->publish,op->uri+offset)==0;
    case 1:return zmq_setsockopt(op->s->subscribe,ZMQ_SUBSCRIBE,"",0)==0;
    default:return zmq_connect(op->s->subscribe,op->uri+offset)==0;
    }
}

bool ff_vive_zmq_release(uint64_t ref,uint64_t object)
{
    ZMQContext *s=((ZMQOp *)(uintptr_t)ref)->s;
    if (object==0) {zmq_ctx_term(s->context);s->context=NULL;}
    else {
        void **socket=object==1?&s->publish:&s->subscribe;
        if (*socket) {zmq_close(*socket);*socket=NULL;}
    }
    return true;
}

bool ff_vive_zmq_setup(uint64_t ref)
{
    ZMQOp *op=(ZMQOp *)(uintptr_t)ref;
    op->s->pkt_size_overflow=0;
    op->h->is_streamed=1;
    if (op->s->pkt_size>0) op->h->max_packet_size=op->s->pkt_size;
    return true;
}

bool ff_vive_zmq_interrupt(uint64_t ref,uint64_t *stop)
{
    *stop=ff_check_interrupt(&((ZMQOp *)(uintptr_t)ref)->h->interrupt_callback);
    return true;
}

bool ff_vive_zmq_poll(uint64_t ref,uint64_t writing,uint64_t *ok,uint64_t *ready)
{
    ZMQContext *s=((ZMQOp *)(uintptr_t)ref)->s;
    zmq_pollitem_t p={.socket=writing?s->publish:s->subscribe,.events=writing?ZMQ_POLLOUT:ZMQ_POLLIN};
    *ok=zmq_poll(&p,1,POLLING_TIME)>=0;*ready=!!(p.revents&p.events);
    return true;
}

bool ff_vive_zmq_now(uint64_t ref,uint64_t *time) { *time=av_gettime_relative(); return true; }

bool ff_vive_zmq_transfer(uint64_t ref,uint64_t writing,uint64_t *count)
{
    ZMQOp *op=(ZMQOp *)(uintptr_t)ref;
    *count=writing?zmq_send(op->s->publish,op->in,op->size,0):zmq_recv(op->s->subscribe,op->out,op->size,0);
    return true;
}

bool ff_vive_zmq_warn(uint64_t ref,uint64_t event)
{
    static const char *const calls[]={"zmq_ctx_new","zmq_socket","zmq_bind","zmq_setsockopt","zmq_connect","zmq_poll","zmq_recv","zmq_send"};
    ZMQOp *op=(ZMQOp *)(uintptr_t)ref;
    if (event==0) av_log(op->h,AV_LOG_ERROR,"Error occurred during zmq_ctx_new()\n");
    else if (event==8) av_log(op->h,AV_LOG_ERROR,"URL %s lacks prefix\n",op->uri);
    else av_log(op->h,AV_LOG_ERROR,"Error occurred during %s(): %s\n",calls[event],ZMQ_STRERROR);
    return true;
}

bool ff_vive_zmq_overflow(uint64_t ref,uint64_t size)
{
    ZMQOp *op=(ZMQOp *)(uintptr_t)ref;
    op->s->pkt_size_overflow=FFMAX(op->s->pkt_size_overflow,(int)size);
    av_log(op->h,AV_LOG_WARNING,"Message exceeds available space in the buffer. Message will be truncated. Setting -pkt_size %d may resolve the issue.\n",op->s->pkt_size_overflow);
    return true;
}

static int zmq_proto_open(URLContext *h,const char *uri,int flags)
{
    ZMQOp op={.h=h,.s=h->priv_data,.uri=uri};
    uint64_t offset,status;
    return vive_url_zmq_scheme((uint8_t *)uri,strlen(uri),&offset) &&
           vive_url_zmq_open((uintptr_t)&op,offset,!!(h->flags&AVIO_FLAG_WRITE),!!(h->flags&AVIO_FLAG_READ),
                             AVERROR(EINVAL),AVERROR_EXTERNAL,&status)?(int)status:AVERROR_BUG;
}

static int zmq_io(ZMQOp *op,int writing)
{
    uint64_t status;
    return vive_url_zmq_io((uintptr_t)op,writing,op->size,op->h->rw_timeout,AVERROR_EXIT,AVERROR(ETIMEDOUT),
                           AVERROR_EXTERNAL,&status)?(int)status:AVERROR_BUG;
}

static int zmq_proto_read(URLContext *h,uint8_t *buf,int size)
{
    ZMQOp op={.h=h,.s=h->priv_data,.out=buf,.size=size};
    return zmq_io(&op,0);
}

static int zmq_proto_write(URLContext *h,const uint8_t *buf,int size)
{
    ZMQOp op={.h=h,.s=h->priv_data,.in=buf,.size=size};
    return zmq_io(&op,1);
}

static int zmq_proto_close(URLContext *h)
{
    ZMQOp op={.h=h,.s=h->priv_data};
    return vive_url_zmq_close((uintptr_t)&op)?0:AVERROR_BUG;
}
