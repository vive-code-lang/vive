/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <arpa/inet.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <srt/srt.h>
#include "libavformat/url.h"
#include "libavutil/log.h"

static char accepted[514];
typedef struct Interrupt { int listener, announced, stop; } Interrupt;
static int interrupt(void *data)
{
    Interrupt *state = data;
    if (state->listener && !state->announced) {
        puts("listening");
        state->announced=1;
    }
    return state->stop;
}
static void capture(void *object,int level,const char *format,va_list args)
{
    char msg[800];
    vsnprintf(msg,sizeof(msg),format,args);
    if (!strncmp(msg,"accept streamid [",17)) {
        char *end=strchr(msg+17,']');
        if(end) { *end=0; snprintf(accepted,sizeof(accepted),"%s",msg+17); }
    }
}
static int native_open(int listener,int writing,const char *ip,int port,const char *password,const char *stream,const char *local_ip)
{
    srt_startup();
    srt_setloglevel(2);
    SRTSOCKET fd=srt_create_socket();
    int latency=30, limit=5000, yes=1;
    SRT_TRANSTYPE live=SRTT_LIVE;
    srt_setsockflag(fd,SRTO_TRANSTYPE,&live,sizeof(live));
    srt_setsockflag(fd,SRTO_LATENCY,&latency,sizeof(latency));
    srt_setsockflag(fd,SRTO_RCVTIMEO,&limit,sizeof(limit));
    srt_setsockflag(fd,SRTO_SNDTIMEO,&limit,sizeof(limit));
    if(writing) srt_setsockflag(fd,SRTO_SENDER,&yes,sizeof(yes));
    if(*password) {
        int bits=16;
        srt_setsockflag(fd,SRTO_PBKEYLEN,&bits,sizeof(bits));
        srt_setsockflag(fd,SRTO_PASSPHRASE,password,strlen(password));
    }
    if(*stream) srt_setsockflag(fd,SRTO_STREAMID,stream,strlen(stream));
    struct sockaddr_storage addr={0};
    int len;
    if(strchr(ip,':')) {
        struct sockaddr_in6 *v6=(struct sockaddr_in6 *)&addr;
        v6->sin6_family=AF_INET6; v6->sin6_port=htons(port);
        inet_pton(AF_INET6,ip,&v6->sin6_addr); len=sizeof(*v6);
    } else {
        struct sockaddr_in *v4=(struct sockaddr_in *)&addr;
        v4->sin_family=AF_INET; v4->sin_port=htons(port);
        inet_pton(AF_INET,ip,&v4->sin_addr); len=sizeof(*v4);
    }
    if(local_ip) {
        struct sockaddr_in local={.sin_family=AF_INET,.sin_port=htons(port)};
        inet_pton(AF_INET,local_ip,&local.sin_addr);
        if(srt_setsockflag(fd,SRTO_RENDEZVOUS,&yes,sizeof(yes))<0 ||
           srt_bind(fd,(struct sockaddr *)&local,sizeof(local))<0) return -1;
        puts("bound");
    }
    if(listener) {
        if(srt_bind(fd,(struct sockaddr *)&addr,len)<0 || srt_listen(fd,1)<0) return -1;
        puts("listening");
        SRTSOCKET child=srt_accept(fd,NULL,NULL);
        srt_close(fd); fd=child;
        if(fd>=0) { int n=sizeof(accepted);srt_getsockflag(fd,SRTO_STREAMID,accepted,&n); }
    } else if(srt_connect(fd,(struct sockaddr *)&addr,len)<0) { srt_close(fd); return -1; }
    return fd;
}
int main(int argc,char **argv)
{
    setvbuf(stdout,NULL,_IOLBF,0);
    av_log_set_level(AV_LOG_VERBOSE); av_log_set_callback(capture);
    int native=!strcmp(argv[1],"native"), listen=!strcmp(argv[3],"listen");
    int write=strchr(argv[2],'w')!=NULL, read=strchr(argv[2],'r')!=NULL, fd=-1;
    URLContext *h=NULL;
    Interrupt signals={.listener=listen};
    AVIOInterruptCB cb={interrupt,&signals};
    int status;
    if(native) {
        fd=native_open(listen,write,argv[4],atoi(argv[5]),argv[6],argv[7],argc>8?argv[8]:NULL);
        status=fd<0?fd:0;
    } else {
        int flags=(write?AVIO_FLAG_WRITE:0)|(read?AVIO_FLAG_READ:0)|(strchr(argv[2],'n')?AVIO_FLAG_NONBLOCK:0);
        status=ffurl_open_whitelist(&h,argv[4],flags,&cb,NULL,NULL,NULL,NULL);
    }
    printf("open %d %d %s\n",status,h?h->max_packet_size:0,*accepted?accepted:"-");
    if(status<0) return 0;
    char line[8192]; unsigned char data[4096];
    while(fgets(line,sizeof(line),stdin)) {
        if(line[0]=='r') {
            int n=atoi(line+1);
            int got=native?srt_recvmsg(fd,(char *)data,n):h->prot->url_read(h,data,n);
            printf("read %d ",got);
            if (native && got < 0) printf("%s",srt_getlasterror_str());
            for(int i=0;i<got;++i) printf("%02x",data[i]);
            putchar('\n');
        } else if(line[0]=='w') {
            int n=strcspn(line+1,"\r\n")/2;
            for(int i=0;i<n;++i) { unsigned v;sscanf(line+1+2*i,"%2x",&v); data[i]=v; }
            int sent=native?srt_sendmsg(fd,(char *)data,n,-1,1):h->prot->url_write(h,data,n);
            printf("write %d\n",sent);
        } else if(line[0]=='i') { signals.stop=1; puts("interrupt"); }
        else break;
    }
    if(native) { status=srt_close(fd);srt_cleanup(); }
    else status=ffurl_closep(&h);
    printf("close %d\n",status);return 0;
}
