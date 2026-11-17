/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>

static RTMP_HTTPContext *rtmp_tunnel_state(uint64_t ref) { return ((URLContext *)(uintptr_t)ref)->priv_data; }
bool ff_vive_rtmp_tunnel_size(uint64_t ref, uint64_t *used, uint64_t *capacity)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    *used = rt->out_size; *capacity = rt->out_capacity;
    return true;
}
bool ff_vive_rtmp_tunnel_grow(uint64_t ref, uint64_t capacity, uint64_t *result)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    rt->out_capacity = capacity;
    *result = av_reallocp(&rt->out_data, rt->out_capacity);
    return true;
}
bool ff_vive_rtmp_tunnel_clear(uint64_t ref)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    rt->out_size = rt->out_capacity = 0;
    return true;
}
bool ff_vive_rtmp_tunnel_append(uint64_t ref, const uint8_t *src, size_t n)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    if (n) memcpy(rt->out_data + rt->out_size, src, n);
    rt->out_size += n;
    return true;
}
bool ff_vive_rtmp_tunnel_seq(uint64_t ref, uint64_t *seq)
{
    *seq = rtmp_tunnel_state(ref)->seq++;
    return true;
}
bool ff_vive_rtmp_tunnel_issue(uint64_t ref, const uint8_t *cmd, size_t n, uint64_t seq, uint64_t *status)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    char url[2048];
    ff_url_join(url,sizeof(url),"http",NULL,rt->host,rt->port,"/%.*s/%s/%d",(int)n,(const char *)cmd,rt->client_id,(int)seq);
    int ret = av_opt_set_bin(rt->stream->priv_data, "post_data", rt->out_data, rt->out_size, 0);
    *status = ret < 0 ? ret : ff_http_do_new_request(rt->stream,url);
    return true;
}
bool ff_vive_rtmp_tunnel_poll(uint64_t ref, uint64_t *status)
{
    uint8_t interval;
    *status = ffurl_read(rtmp_tunnel_state(ref)->stream, &interval, 1);
    return true;
}
bool ff_vive_rtmp_tunnel_delivered(uint64_t ref) { rtmp_tunnel_state(ref)->out_size = 0; return true; }
bool ff_vive_rtmp_tunnel_read_count(uint64_t ref, uint64_t n) { rtmp_tunnel_state(ref)->nb_bytes_read = n; return true; }
bool ff_vive_rtmp_tunnel_read(uint64_t ref, uint8_t *dst, size_t n, uint64_t *status)
{
    *status = ffurl_read(rtmp_tunnel_state(ref)->stream, dst, n);
    return true;
}
bool ff_vive_rtmp_tunnel_activity(uint64_t ref, uint64_t *queued, uint64_t *received)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    *queued = rt->out_size; *received = rt->nb_bytes_read;
    return true;
}
bool ff_vive_rtmp_tunnel_wait(uint64_t ref) { av_usleep(50000); return true; }
bool ff_vive_rtmp_tunnel_finish(uint64_t ref) { rtmp_tunnel_state(ref)->finishing = 1; return true; }
bool ff_vive_rtmp_tunnel_release(uint64_t ref)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    av_freep(&rt->out_data); ffurl_closep(&rt->stream);
    return true;
}
bool ff_vive_rtmp_tunnel_alloc(uint64_t ref, uint64_t secure, uint64_t port, uint64_t *status)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    URLContext *h = (URLContext *)(uintptr_t)ref;
    char url[1024];
    rt->port = port;
    ff_url_join(url,sizeof(url),secure ? "https":"http",NULL,rt->host,rt->port,"/open/1");
    *status = ffurl_alloc(&rt->stream,url,AVIO_FLAG_READ_WRITE,&h->interrupt_callback);
    return true;
}
bool ff_vive_rtmp_tunnel_headers(uint64_t ref, const uint8_t *headers, size_t n)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    av_opt_set(rt->stream->priv_data,"headers",(const char *)headers,0);
    av_opt_set(rt->stream->priv_data,"multiple_requests","1",0);
    av_opt_set_bin(rt->stream->priv_data,"post_data",(const uint8_t *)"",1,0);
    return true;
}
bool ff_vive_rtmp_tunnel_allow(uint64_t ref, uint64_t *status)
{
    RTMP_HTTPContext *rt = rtmp_tunnel_state(ref);
    URLContext *h = (URLContext *)(uintptr_t)ref;
    *status = 0;
    if (!rt->stream->protocol_whitelist && h->protocol_whitelist && !(rt->stream->protocol_whitelist = av_strdup(h->protocol_whitelist))) *status = AVERROR(ENOMEM);
    return true;
}
bool ff_vive_rtmp_tunnel_connect(uint64_t ref, uint64_t *status)
{
    *status = ffurl_connect(rtmp_tunnel_state(ref)->stream,NULL);
    return true;
}
bool ff_vive_rtmp_tunnel_ready(uint64_t ref) { rtmp_tunnel_state(ref)->initialized = 1; return true; }

static int rtmp_http_open(URLContext *h,const char *url,int flags)
{
    RTMP_HTTPContext *rt = h->priv_data;
    uint64_t status;
    av_url_split(NULL,0,NULL,0,rt->host,sizeof(rt->host),&rt->port,NULL,0,url);
    return vive_rtmp_tunnel_open((uintptr_t)h,(uint8_t *)rt->client_id,sizeof(rt->client_id),rt->tls,rt->port,AVERROR_EOF,AVERROR(EIO),&status) ? (int)status : AVERROR_BUG;
}
static int rtmp_http_read(URLContext *h,uint8_t *dst,int n)
{
    RTMP_HTTPContext *rt = h->priv_data;
    uint64_t status;
    return vive_rtmp_tunnel_read((uintptr_t)h,dst,n,rt->finishing,h->flags & AVIO_FLAG_NONBLOCK,AVERROR_EOF,AVERROR(EAGAIN),&status) ? (int)status : AVERROR_BUG;
}
bool ff_vive_rtmp_tunnel_drain(uint64_t ref, uint64_t *status)
{
    uint8_t discard[2048];
    int ret = rtmp_http_read((URLContext *)(uintptr_t)ref, discard, sizeof(discard));
    *status = ret == AVERROR_EOF || ret == AVERROR(EAGAIN) ? 0 : ret;
    return true;
}
static int rtmp_http_write(URLContext *h,const uint8_t *src,int n)
{
    uint64_t status;
    return vive_rtmp_tunnel_write((uintptr_t)h,src,n,&status) ? (int)status : AVERROR_BUG;
}
static int rtmp_http_close(URLContext *h)
{
    RTMP_HTTPContext *rt = h->priv_data;
    uint64_t status;
    return vive_rtmp_tunnel_close((uintptr_t)h,rt->initialized,&status) ? (int)status : AVERROR_BUG;
}
