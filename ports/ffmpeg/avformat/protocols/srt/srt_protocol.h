/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_srt.h>

typedef struct ViveSRTSetup {
    const char *uri;
    char hostname[1024];
    struct addrinfo *first, *current;
} ViveSRTSetup;
typedef struct ViveSRT {
    URLContext *h;
    ViveSRTSetup *open;
    const uint8_t *src;
    uint8_t *dst;
    int size;
} ViveSRT;
#define SRT_JOB ((ViveSRT *)(uintptr_t)ref)
#define SRT_STATE ((SRTContext *)SRT_JOB->h->priv_data)
#include <srt_options.h>

bool ff_vive_srt_last(uint64_t ref, uint64_t *result)
{
    int system_error = 0, library = srt_getlasterror(&system_error);
    uint64_t report;
    if (!vive_srt_error(library,system_error,SRT_EASYNCRCV,SRT_EASYNCSND,AVERROR(EAGAIN),AVERROR_UNKNOWN,result,&report))
        return false;
    if (report) av_log(SRT_JOB->h, AV_LOG_ERROR, "%s\n", srt_getlasterror_str());
    return true;
}
bool ff_vive_srt_async(uint64_t fd,uint64_t receive,uint64_t *result)
{
    int zero = 0;
    *result = srt_setsockopt(fd,0,receive ? SRTO_RCVSYN : SRTO_SNDSYN,&zero,sizeof(zero));
    return true;
}
bool ff_vive_srt_epoll(uint64_t *eid)
{
    *eid = srt_epoll_create();
    return true;
}
bool ff_vive_srt_watch(uint64_t eid,uint64_t fd,uint64_t writing,uint64_t *result)
{
    int modes = SRT_EPOLL_ERR | (writing ? SRT_EPOLL_OUT : SRT_EPOLL_IN);
    *result = srt_epoll_add_usock(eid,fd,&modes);
    return true;
}
bool ff_vive_srt_release_epoll(uint64_t eid)
{
    srt_epoll_release(eid);
    return true;
}
bool ff_vive_srt_poll(uint64_t eid,uint64_t writing,uint64_t interval,uint64_t *result,uint64_t *timed,uint64_t *errors)
{
    int len = 1, errlen = 1;
    SRTSOCKET ready[1], error[1];
    int n = writing ? srt_epoll_wait(eid,error,&errlen,ready,&len,interval,NULL,NULL,NULL,NULL)
                    : srt_epoll_wait(eid,ready,&len,error,&errlen,interval,NULL,NULL,NULL,NULL);
    *result = n;
    *timed = n < 0 && srt_getlasterror(NULL) == SRT_ETIMEOUT;
    *errors = errlen != 0;
    return true;
}
bool ff_vive_srt_interrupt(uint64_t ref,uint64_t *stop)
{
    *stop = ff_check_interrupt(&SRT_JOB->h->interrupt_callback);
    return true;
}
bool ff_vive_srt_now(uint64_t *stamp)
{
    *stamp = av_gettime_relative();
    return true;
}
bool ff_vive_srt_notice(uint64_t ref,uint64_t event,uint64_t result)
{
    URLContext *h = SRT_JOB->h;
    switch (event) {
    case 0: av_log(h,AV_LOG_DEBUG,"libsrt_socket_nonblock failed\n"); break;
    case 1: av_log(h,AV_LOG_WARNING,"setsockopt(SRTO_REUSEADDR) failed\n"); break;
    case 2: av_log(h,AV_LOG_ERROR,"Port missing in uri\n"); break;
    case 3: av_log(h,AV_LOG_WARNING,"Connection to %s failed (%s), trying next address\n",h->filename,av_err2str((int)result)); break;
    case 4: av_log(h,AV_LOG_ERROR,"Connection to %s failed: %s\n",h->filename,av_err2str((int)result)); break;
    }
    return true;
}
bool ff_vive_srt_close_fd(uint64_t fd)
{
    srt_close(fd);
    return true;
}
bool ff_vive_srt_bind(uint64_t ref,uint64_t fd,uint64_t *result)
{
    struct addrinfo *ai = SRT_JOB->open->current;
    *result = srt_bind(fd,ai->ai_addr,ai->ai_addrlen);
    return true;
}
/* Rendezvous peers use the same port on their respective interfaces.
 * Ask the kernel which local address routes to this peer before binding. */
bool ff_vive_srt_rendezvous_bind(uint64_t ref, uint64_t fd, uint64_t port, uint64_t *status)
{
    struct addrinfo *peer = SRT_JOB->open->current;
    struct sockaddr_storage local;
    socklen_t len = sizeof(local);
    int probe = ff_socket(peer->ai_family, SOCK_DGRAM, 0, SRT_JOB->h);
    if (probe < 0) {
        *status = ff_neterrno();
        return true;
    }
    int err = connect(probe, peer->ai_addr, peer->ai_addrlen);
    if (!err)
        err = getsockname(probe, (struct sockaddr *)&local, &len);
    *status = err ? ff_neterrno() : 0;
    closesocket(probe);
    if (err)
        return true;
    if (local.ss_family == AF_INET)
        ((struct sockaddr_in *)&local)->sin_port = htons(port);
#if HAVE_STRUCT_SOCKADDR_IN6
    else if (local.ss_family == AF_INET6)
        ((struct sockaddr_in6 *)&local)->sin6_port = htons(port);
#endif
    if (srt_bind(fd, (struct sockaddr *)&local, len) < 0)
        return ff_vive_srt_last(ref, status);
    return true;
}
bool ff_vive_srt_listen(uint64_t fd,uint64_t *result)
{
    *result = srt_listen(fd,1);
    return true;
}
bool ff_vive_srt_accept(uint64_t fd,uint64_t *result)
{
    *result = srt_accept(fd,NULL,NULL);
    return true;
}
bool ff_vive_srt_reuse(uint64_t fd,uint64_t *result)
{
    int yes = 1;
    *result = srt_setsockopt(fd,SOL_SOCKET,SRTO_REUSEADDR,&yes,sizeof(yes));
    return true;
}
static int vive_srt_get(URLContext *h,int fd,SRT_SOCKOPT option,const char *name,void *out,int *size)
{
    if (srt_getsockopt(fd,0,option,out,size) >= 0) return 0;
    av_log(h,AV_LOG_ERROR,"failed to get option %s on socket: %s\n",name,srt_getlasterror_str());
    return AVERROR(EIO);
}
bool ff_vive_srt_stream_name(uint64_t ref,uint64_t fd)
{
    char stream[513];
    int n = sizeof(stream);
    if (!vive_srt_get(SRT_JOB->h,fd,SRTO_STREAMID,"SRTO_STREAMID",stream,&n))
        av_log(SRT_JOB->h,AV_LOG_VERBOSE,"accept streamid [%s], length %d\n",stream,n);
    return true;
}
bool ff_vive_srt_connect(uint64_t ref,uint64_t fd,uint64_t *status)
{
    struct addrinfo *ai = SRT_JOB->open->current;
    *status = srt_connect(fd,ai->ai_addr,ai->ai_addrlen);
    return true;
}
bool ff_vive_srt_startup(uint64_t *result)
{
    *result = srt_startup();
    return true;
}
bool ff_vive_srt_cleanup(void)
{
    srt_cleanup();
    return true;
}
bool ff_vive_srt_query(uint64_t ref,uint64_t at,uint64_t *result)
{
    *result = ff_parse_opts_from_query_string(SRT_STATE,SRT_JOB->open->uri + at,0);
    return true;
}
bool ff_vive_srt_split(uint64_t ref,uint8_t *scheme,size_t cap,uint64_t *size,uint64_t *port,
                       uint64_t *mode,uint64_t *timeout,uint64_t *accept_timeout)
{
    ViveSRTSetup *q=SRT_JOB->open;
    int dest;
    av_url_split((char *)scheme,cap,NULL,0,q->hostname,sizeof(q->hostname),&dest,NULL,0,q->uri);
    *size=strlen((const char *)scheme); *port=dest; *mode=SRT_STATE->mode;
    *timeout=SRT_STATE->rw_timeout; *accept_timeout=SRT_STATE->listen_timeout;
    return true;
}
bool ff_vive_srt_resolve(uint64_t ref,uint64_t port,uint64_t passive,uint64_t *result)
{
    ViveSRTSetup *q = SRT_JOB->open;
    struct addrinfo hints = { .ai_family=AF_UNSPEC,.ai_socktype=SOCK_DGRAM,.ai_flags=passive ? AI_PASSIVE : 0 };
    char service[10];
    snprintf(service,sizeof(service),"%d",(int)port);
    int n = getaddrinfo(*q->hostname ? q->hostname : NULL,service,&hints,&q->first);
    q->current=q->first;
    if (n) av_log(SRT_JOB->h,AV_LOG_ERROR,"Failed to resolve hostname %s: %s\n",q->hostname,gai_strerror(n));
    *result=n;
    return true;
}
bool ff_vive_srt_more(uint64_t ref,uint64_t *more)
{
    *more=SRT_JOB->open->current->ai_next != NULL;
    return true;
}
bool ff_vive_srt_next(uint64_t ref)
{
    SRT_JOB->open->current=SRT_JOB->open->current->ai_next;
    return true;
}
bool ff_vive_srt_free_addrs(uint64_t ref)
{
    freeaddrinfo(SRT_JOB->open->first);
    return true;
}
bool ff_vive_srt_create(uint64_t ref,uint64_t *fd)
{
#if SRT_VERSION_VALUE >= 0x010401
    *fd=srt_create_socket();
#else
    struct addrinfo *ai=SRT_JOB->open->current;
    *fd=srt_socket(ai->ai_family,ai->ai_socktype,0);
#endif
    return true;
}
bool ff_vive_srt_buffers(uint64_t ref,uint64_t *receive,uint64_t *send)
{
    *receive=SRT_STATE->recv_buffer_size; *send=SRT_STATE->send_buffer_size;
    return true;
}
bool ff_vive_srt_set_buffer(uint64_t fd,uint64_t write,uint64_t size)
{
    int value=size;
    srt_setsockopt(fd,SOL_SOCKET,write?SRTO_UDP_SNDBUF:SRTO_UDP_RCVBUF,&value,sizeof(value));
    return true;
}
bool ff_vive_srt_timeout(uint64_t ref,uint64_t timeout)
{
    SRT_JOB->h->rw_timeout=timeout;
    return true;
}
bool ff_vive_srt_payload(uint64_t ref,uint64_t fd,uint64_t *status,uint64_t *value)
{
    int out=0,n=sizeof(out);
    *status=vive_srt_get(SRT_JOB->h,fd,SRTO_PAYLOADSIZE,"SRTO_PAYLOADSIZE",&out,&n);
    *value=out;
    return true;
}
bool ff_vive_srt_max(uint64_t ref,uint64_t size)
{
    SRT_JOB->h->max_packet_size=size;
    return true;
}
bool ff_vive_srt_connected(uint64_t ref,uint64_t fd,uint64_t eid)
{
    SRT_JOB->h->is_streamed=1;
    SRT_STATE->fd=fd; SRT_STATE->eid=eid;
    return true;
}
bool ff_vive_srt_transfer(uint64_t ref,uint64_t fd,uint64_t writing,uint64_t *status)
{
    ViveSRT *q=SRT_JOB;
    *status=writing?srt_sendmsg(fd,(const char *)q->src,q->size,-1,1):srt_recvmsg(fd,(char *)q->dst,q->size);
    return true;
}
static int libsrt_open(URLContext *h,const char *uri,int flags)
{
    ViveSRTSetup setup={.uri=uri};
    ViveSRT q={.h=h,.open=&setup};
    uint8_t scheme[5];
    uint64_t status;
    return vive_url_srt_open((uintptr_t)&q,(const uint8_t *)uri,strlen(uri),scheme,sizeof(scheme),flags & AVIO_FLAG_WRITE,
                             SRTT_INVALID,POLLING_TIME,AVERROR(EINVAL),AVERROR(EAGAIN),AVERROR(EIO),AVERROR(ETIMEDOUT),
                             AVERROR_EXIT,AVERROR_UNKNOWN,&status) ? (int)status : AVERROR_BUG;
}
static int srt_io(ViveSRT *q,int writing)
{
    SRTContext *s=q->h->priv_data;
    uint64_t status;
    return vive_url_srt_io((uintptr_t)q,s->fd,s->eid,writing,q->h->flags & AVIO_FLAG_NONBLOCK,q->h->rw_timeout,
                           POLLING_TIME,AVERROR(EAGAIN),AVERROR(EIO),AVERROR(ETIMEDOUT),AVERROR_EXIT,
                           &status) ? (int)status : AVERROR_BUG;
}
static int libsrt_read(URLContext *h,uint8_t *buf,int size)
{
    ViveSRT q={.h=h,.dst=buf,.size=size};
    return srt_io(&q,0);
}
static int libsrt_write(URLContext *h,const uint8_t *buf,int size)
{
    ViveSRT q={.h=h,.src=buf,.size=size};
    return srt_io(&q,1);
}
static int libsrt_close(URLContext *h)
{
    SRTContext *s=h->priv_data;
    return vive_url_srt_close(s->fd,s->eid) ? 0 : AVERROR_BUG;
}
