/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zmq.h>
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/time.h"

static int stop(void *opaque) { return *(int *)opaque; }

static int endpoint(void *socket,char *dst,size_t capacity)
{
    if (zmq_bind(socket,"tcp://127.0.0.1:*")) return -1;
    return zmq_getsockopt(socket,ZMQ_LAST_ENDPOINT,dst,&capacity);
}

static int subscribe(void *xpub)
{
    uint8_t cmd[8];
    return zmq_recv(xpub,cmd,sizeof(cmd),0)==1 && cmd[0]==1;
}

static void show(const char *name,int ret,const uint8_t *buf)
{
    printf("%s %d ",name,ret);
    for (int i=0;i<ret;i++) printf("%02x",buf[i]);
    puts("");
}

static int incoming(void *z)
{
    char address[128],url[144];
    void *xpub=zmq_socket(z,ZMQ_XPUB);
    int timeout=3000;
    zmq_setsockopt(xpub,ZMQ_RCVTIMEO,&timeout,sizeof(timeout));
    if (endpoint(xpub,address,sizeof(address))) return 2;
    snprintf(url,sizeof(url),"zmq:%s",address);
    URLContext *h=NULL;
    int cancelled=0;
    AVIOInterruptCB cb={stop,&cancelled};
    AVDictionary *opts=NULL;
    av_dict_set(&opts,"pkt_size","19",0);
    av_dict_set(&opts,"rw_timeout","20000",0);
    int ret=ffurl_open_whitelist(&h,url,AVIO_FLAG_READ,&cb,&opts,NULL,NULL,NULL);
    printf("open %d max %d stream %d\n",ret,h?h->max_packet_size:0,h?h->is_streamed:0);
    if (!h || !subscribe(xpub)) return 3;
    uint8_t data[64],out[4];
    for (int i=0;i<sizeof(data);i++)data[i]=(uint8_t)(i*7);
    for (int i=0;i<4;i++) {
        const int sizes[]={0,4,19,61};
        zmq_send(xpub,data,sizes[i],0);
        show("read",h->prot->url_read(h,out,sizeof(out)),out);
    }
    ret=h->prot->url_read(h,out,sizeof(out));printf("timeout %d\n",ret);
    cancelled=1;ret=h->prot->url_read(h,out,sizeof(out));printf("cancel %d\n",ret);
    ret=ffurl_closep(&h);printf("close %d\n",ret);
    av_dict_free(&opts);zmq_close(xpub);return 0;
}

static int outgoing(void *z,int duplex)
{
    char address[128],url[144];
    struct sockaddr_in addr={.sin_family=AF_INET,.sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    socklen_t length=sizeof(addr);
    int reserve=socket(AF_INET,SOCK_STREAM,0);
    if (reserve<0 || bind(reserve,(struct sockaddr *)&addr,length) || getsockname(reserve,(struct sockaddr *)&addr,&length)) return 2;
    snprintf(address,sizeof(address),"tcp://127.0.0.1:%u",ntohs(addr.sin_port));
    close(reserve);
    snprintf(url,sizeof(url),"zmq:%s",address);
    URLContext *h=NULL;
    AVDictionary *opts=NULL;
    av_dict_set(&opts,"pkt_size","12",0);
    av_dict_set(&opts,"rw_timeout","20000",0);
    int opened=ffurl_open_whitelist(&h,url,duplex?AVIO_FLAG_READ_WRITE:AVIO_FLAG_WRITE,NULL,&opts,NULL,NULL,NULL);
    printf("open %d max %d stream %d\n",opened,h?h->max_packet_size:0,h?h->is_streamed:0);
    if (!h) return 3;
    void *sub=NULL;
    if (!duplex) {
        sub=zmq_socket(z,ZMQ_SUB);
        if (zmq_setsockopt(sub,ZMQ_SUBSCRIBE,"",0)||zmq_connect(sub,address))return 4;
    }
    uint8_t data[16]={0,0x23,0xff,7},buf[12];
    int got,ready=0;
    int64_t until=av_gettime_relative()+4000000;
    do {
        ffurl_write(h,data,1);
        if (duplex) got=h->prot->url_read(h,buf,sizeof(buf));
        else {
            zmq_pollitem_t wait={.socket=sub,.events=ZMQ_POLLIN};
            got=zmq_poll(&wait,1,20)>0?zmq_recv(sub,buf,sizeof(buf),0):-1;
        }
        if (got==1) ready=1;
    } while (!ready&&av_gettime_relative()<until);
    if (!ready)return 5;
    printf("write %d too-large %d\n",ffurl_write(h,data,4),ffurl_write(h,data,13));
    do got=duplex?h->prot->url_read(h,buf,sizeof(buf)):zmq_recv(sub,buf,sizeof(buf),0);while(got==1);
    show("delivered",got,buf);
    printf("close %d\n",ffurl_closep(&h));
    if(sub)zmq_close(sub);
    av_dict_free(&opts);return 0;
}

static int source(void *z)
{
    char address[128];
    void *pub=zmq_socket(z,ZMQ_XPUB);
    int timeout=6000;
    zmq_setsockopt(pub,ZMQ_RCVTIMEO,&timeout,sizeof(timeout));
    if (endpoint(pub,address,sizeof(address)))return 2;
    printf("zmq:%s\n",address);fflush(stdout);
    if (!subscribe(pub))return 3;
    uint8_t payload[128];
    for (int i=0;i<128;i++)payload[i]=(uint8_t)(i*17+3);
    for (int i=0;i<20;i++)zmq_send(pub,payload,sizeof(payload),0);
    zmq_close(pub);
    return 0;
}

int main(int argc,char **argv)
{
    if (argc!=2)return 2;
    av_log_set_level(AV_LOG_QUIET);
    void *z=zmq_ctx_new();
    int ret=!strcmp(argv[1],"input")?incoming(z):!strcmp(argv[1],"cli")?source(z):outgoing(z,!strcmp(argv[1],"duplex"));
    zmq_ctx_term(z);
    return ret;
}
