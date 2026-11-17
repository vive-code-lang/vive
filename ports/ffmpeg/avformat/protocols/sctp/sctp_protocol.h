/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_sctp.h>

typedef struct SCTPRef { URLContext *h; } SCTPRef;

typedef struct SCTPConnect {
    SCTPRef endpoint;
    const char *uri;
    struct addrinfo *head, *current;
    char host[1024];
    int port;
} SCTPConnect;

bool ff_vive_sctp_query(uint64_t ref, uint64_t at, uint64_t *status)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    *status = ff_parse_opts_from_query_string(op->endpoint.h->priv_data, op->uri + at, 0);
    return true;
}

bool ff_vive_sctp_resolve(uint64_t ref)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    struct addrinfo hints = { .ai_family = AF_UNSPEC, .ai_socktype = SOCK_STREAM };
    char port[10];
    snprintf(port, sizeof(port), "%d", op->port);
    int err = getaddrinfo(op->host, port, &hints, &op->head);
    if (err) av_log(op->endpoint.h, AV_LOG_ERROR, "Failed to resolve hostname %s: %s\n", op->host, gai_strerror(err));
    op->current = op->head;
    return err == 0;
}

bool ff_vive_sctp_options(uint64_t ref, uint64_t *listener, uint64_t *streams)
{
    SCTPContext *s = ((SCTPRef *)(uintptr_t)ref)->h->priv_data;
    *listener = s->listen;
    *streams = s->max_streams;
    return true;
}

bool ff_vive_sctp_next(uint64_t ref, uint64_t *more)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    op->current = op->current->ai_next;
    *more = op->current != NULL;
    return true;
}

bool ff_vive_sctp_socket(uint64_t ref, uint64_t *fd)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    *fd = ff_socket(op->current->ai_family, SOCK_STREAM, IPPROTO_SCTP, op->endpoint.h);
    return true;
}

bool ff_vive_sctp_accept(uint64_t ref, uint64_t fd, uint64_t *accepted)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    SCTPContext *s = op->endpoint.h->priv_data;
    *accepted = ff_listen_bind((int)fd, op->current->ai_addr, op->current->ai_addrlen, s->listen_timeout, op->endpoint.h);
    return true;
}

bool ff_vive_sctp_connect(uint64_t ref, uint64_t fd, uint64_t *status)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    SCTPContext *s = op->endpoint.h->priv_data;
    *status = ff_listen_connect((int)fd, op->current->ai_addr, op->current->ai_addrlen, s->timeout, op->endpoint.h, op->current->ai_next != NULL);
    return true;
}

bool ff_vive_sctp_events(uint64_t ref, uint64_t fd)
{
    struct sctp_event_subscribe events = { .sctp_data_io_event = 1 };
    return setsockopt((int)fd, IPPROTO_SCTP, SCTP_EVENTS, &events, sizeof(events)) == 0;
}

bool ff_vive_sctp_stream_limit(uint64_t ref, uint64_t fd, uint64_t streams)
{
    struct sctp_initmsg params = { .sinit_max_instreams = streams, .sinit_num_ostreams = streams };
    return setsockopt((int)fd, IPPROTO_SCTP, SCTP_INITMSG, &params, sizeof(params)) == 0;
}

bool ff_vive_sctp_close(uint64_t fd) { closesocket((int)fd); return true; }

bool ff_vive_sctp_install(uint64_t ref, uint64_t fd)
{
    SCTPConnect *op = (SCTPConnect *)(uintptr_t)ref;
    ((SCTPContext *)op->endpoint.h->priv_data)->fd = (int)fd;
    op->endpoint.h->is_streamed = 1;
    return true;
}

bool ff_vive_sctp_notice(uint64_t ref, uint64_t kind)
{
    URLContext *h = ((SCTPRef *)(uintptr_t)ref)->h;
    SCTPContext *s = h->priv_data;
    if (!kind) av_log(s, AV_LOG_ERROR, "Port missing in uri\n");
    else if (kind == 1) av_log(h, AV_LOG_ERROR, "SCTP ERROR: Unable to subscribe to events\n");
    else if (kind == 2) av_log(h, AV_LOG_ERROR, "SCTP ERROR: Unable to initialize socket max streams %d\n", s->max_streams);
    else av_log(h, AV_LOG_ERROR, "bad input data\n");
    return true;
}

bool ff_vive_sctp_poll(uint64_t ref, uint64_t writing, uint64_t *status, uint64_t *ready)
{
    SCTPContext *s = ((SCTPRef *)(uintptr_t)ref)->h->priv_data;
    struct pollfd p = { .fd = s->fd, .events = writing ? POLLOUT : POLLIN };
    int ret = poll(&p, 1, 100);
    *status = ret < 0 ? ff_neterrno() : ret;
    *ready = !!(p.revents & p.events);
    return true;
}

/* Linux SCTP ancillary data uses the platform's cmsghdr alignment and layout.
 * The ancillary buffer stays alive through sendmsg/recvmsg. */
union SCTPControl { struct cmsghdr alignment; unsigned char bytes[CMSG_SPACE(sizeof(struct sctp_sndrcvinfo))]; };

bool ff_vive_sctp_receive(uint64_t ref, uint8_t *data, size_t size, uint64_t tagged, uint64_t *status, uint64_t *stream)
{
    SCTPContext *s = ((SCTPRef *)(uintptr_t)ref)->h->priv_data;
    int got;
    *stream = 0;
    if (tagged) {
        struct iovec payload = { data, size };
        union SCTPControl aux;
        struct msghdr msg = { .msg_iov = &payload, .msg_iovlen = 1, .msg_control = aux.bytes,
                              .msg_controllen = sizeof(aux.bytes) };
        got = recvmsg(s->fd, &msg, 0);
        if (got >= 0) {
            for (struct cmsghdr *c = CMSG_FIRSTHDR(&msg); c; c = CMSG_NXTHDR(&msg,c)) {
                if (c->cmsg_level == IPPROTO_SCTP && c->cmsg_type == SCTP_SNDRCV) {
                    struct sctp_sndrcvinfo info;
                    memcpy(&info, CMSG_DATA(c), sizeof(info));
                    *stream = info.sinfo_stream;
                    break;
                }
            }
        }
    } else got = recv(s->fd, data, size, 0);
    *status = got < 0 ? ff_neterrno() : got;
    return true;
}

bool ff_vive_sctp_transmit(uint64_t ref, const uint8_t *data, size_t size, uint64_t tagged, uint64_t stream, uint64_t *status)
{
    SCTPContext *s = ((SCTPRef *)(uintptr_t)ref)->h->priv_data;
    int sent;
    if (tagged) {
        struct sctp_sndrcvinfo info = { .sinfo_stream=stream };
        struct iovec payload = { (void *)data, size };
        union SCTPControl aux;
        struct msghdr msg = { .msg_iov=&payload, .msg_iovlen=1, .msg_control=aux.bytes, .msg_controllen=sizeof(aux.bytes) };
        struct cmsghdr *c = CMSG_FIRSTHDR(&msg);
        c->cmsg_level = IPPROTO_SCTP; c->cmsg_type = SCTP_SNDRCV; c->cmsg_len = CMSG_LEN(sizeof(info));
        memcpy(CMSG_DATA(c), &info, sizeof(info));
        msg.msg_controllen = c->cmsg_len;
        sent = sendmsg(s->fd, &msg, MSG_EOR | MSG_NOSIGNAL);
    } else sent = send(s->fd, data, size, MSG_NOSIGNAL);
    *status = sent < 0 ? ff_neterrno() : sent;
    return true;
}

static int sctp_open(URLContext *h, const char *uri, int flags)
{
    SCTPConnect op = { .endpoint={h}, .uri=uri };
    uint64_t status;
    av_url_split(NULL, 0, NULL, 0, op.host, sizeof(op.host), &op.port, NULL, 0, uri);
    bool ok = vive_url_sctp_open((uintptr_t)&op, (const uint8_t *)uri, strlen(uri), op.port,
                                 AVERROR(EINVAL), AVERROR(EIO), AVERROR_EXIT, &status);
    if (op.head) freeaddrinfo(op.head);
    return ok ? (int)status : AVERROR_BUG;
}

static int sctp_read(URLContext *h,uint8_t *data,int size)
{
    SCTPRef op = { h };
    uint64_t status;
    return vive_url_sctp_read((uintptr_t)&op, data, size, ((SCTPContext *)h->priv_data)->max_streams,
                              !!(h->flags & AVIO_FLAG_NONBLOCK), AVERROR(EAGAIN), AVERROR(EINVAL), AVERROR_EOF, &status) ? (int)status : AVERROR_BUG;
}

static int sctp_write(URLContext *h,const uint8_t *data,int size)
{
    SCTPRef op = { h };
    uint64_t status;
    return vive_url_sctp_write((uintptr_t)&op, data, size, ((SCTPContext *)h->priv_data)->max_streams,
                               !!(h->flags & AVIO_FLAG_NONBLOCK), AVERROR(EAGAIN), AVERROR(EINVAL), AVERROR_BUG, &status) ? (int)status : AVERROR_BUG;
}
