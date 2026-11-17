/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/tls.h"
#include "libavformat/url.h"
#include "libavutil/log.h"

/* Send identities only across the negotiated encrypted connection. The printed
 * result contains counts, return codes, and a boolean equality observation. */
int main(int argc,char **argv)
{
    int listen=!strcmp(argv[1],"server"),port=atoi(argv[3]),srtp=atoi(argv[4]);
    int udp=strcmp(argv[2],"tls")!=0,external=!strcmp(argv[2],"external");
    uint8_t secret[60]={0},message[61]={0},reply[2]={0},byte=0;
    char uri[256],transport[256];
    URLContext *ctx=NULL,*sock=NULL;
    AVDictionary *opts=NULL;
    int status,empty=0,exported=0,handle=-1,retained=0,match=0;
    av_log_set_level(AV_LOG_QUIET);
    if (listen) av_dict_set(&opts,"listen","1",0);
    if (udp) {
        av_dict_set(&opts,"mtu","1200",0);
        av_dict_set(&opts,"use_srtp",srtp?"1":"0",0);
    }
    for (int i=5;i<argc;i++) {
        char *sep=strchr(argv[i],'=');
        *sep++=0;
        av_dict_set(&opts,argv[i],sep,0);
    }
    if (external) {
        if (listen) snprintf(transport,sizeof(transport),"udp://?localaddr=127.0.0.1&localport=%d&fifo_size=0&pkt_size=1200",port);
        else snprintf(transport,sizeof(transport),"udp://127.0.0.1:%d?localport=0&connect=1&fifo_size=0&pkt_size=1200",port);
        status=ffurl_open_whitelist(&sock,transport,AVIO_FLAG_READ_WRITE,NULL,NULL,NULL,NULL,NULL);
        if (status<0) goto done;
        handle=ffurl_get_file_handle(sock);
        av_dict_set(&opts,"external_sock","1",0);
    }
    snprintf(uri,sizeof(uri),"%s://127.0.0.1:%d",udp?"dtls":"tls",port);
    status=ffurl_open_whitelist(&ctx,uri,AVIO_FLAG_READ_WRITE,NULL,&opts,NULL,NULL,NULL);
    if (status<0)goto done;
    if (external) {
        ff_tls_set_external_socket(ctx,sock);
        do status=ctx->prot->url_handshake(ctx);while(status>0);
        if (status<0)goto done;
    }
    if (udp) {
        exported=ff_dtls_export_materials(ctx,(char *)secret,sizeof(secret));
        if (srtp && exported!=0)goto done;
        if (!srtp) memset(secret,0,sizeof(secret));
    }
    if (listen) {
        status=ffurl_read_complete(ctx,message,sizeof(message));
        if (status!=sizeof(message))goto done;
        match=message[0]==0x63&&!memcmp(secret,message+1,sizeof(secret));
        reply[0]=0xbd;reply[1]=match;
        status=ffurl_write(ctx,reply,sizeof(reply));
    } else {
        ctx->flags|=AVIO_FLAG_NONBLOCK;
        empty=ctx->prot->url_read(ctx,&byte,1);
        ctx->flags&=~AVIO_FLAG_NONBLOCK;
        message[0]=0x63;memcpy(message+1,secret,sizeof(secret));
        status=ffurl_write(ctx,message,sizeof(message));
        if (status!=sizeof(message))goto done;
        status=ffurl_read_complete(ctx,reply,sizeof(reply));
        match=status==2&&reply[0]==0xbd&&reply[1];
    }
done:
    ffurl_closep(&ctx);
    retained=sock&&fcntl(handle,F_GETFD)>=0;
    ffurl_closep(&sock);av_dict_free(&opts);
    printf("status %d empty %d exporter %d matched %d retained %d\n",status,empty,exported,match,retained);
    return 0;
}
