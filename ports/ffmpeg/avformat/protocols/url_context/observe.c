/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avstring.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavformat/avio_internal.h"
#include "libavformat/url.h"

typedef struct Probe {
    const int *script;
    int length,calls,interrupt_at,bytes,seek_kind,change;
} Probe;

static int read_probe(URLContext *h,uint8_t *buf,int n)
{
    Probe *p=h->priv_data;
    int v=p->calls<p->length?p->script[p->calls]:AVERROR_EOF;
    printf(" r%d:%d",n,v);p->calls++;
    if(p->calls==1) {
        if(p->change==1)h->flags|=AVIO_FLAG_NONBLOCK;
        if(p->change==2)h->flags&=~AVIO_FLAG_NONBLOCK;
        if(p->change==3)h->rw_timeout=1;
    }
    if (v>n&&n>=0)v=n;
    if (v>0)for(int i=0;i<v;i++)buf[i]=(p->bytes++)&255;
    return v;
}
static int write_probe(URLContext *h,const uint8_t *buf,int n)
{
    Probe *p=h->priv_data;
    int v=p->calls<p->length?p->script[p->calls]:AVERROR_EOF;
    printf(" w%d:%d:%u",n,v,n>0?buf[0]:0);p->calls++;
    return v>n&&n>=0?n:v;
}
static int interrupt_probe(void *arg)
{
    Probe *p=arg;return p->interrupt_at>=0&&p->calls>=p->interrupt_at;
}
static int64_t seek_probe(URLContext *h,int64_t offset,int whence)
{
    Probe *p=h->priv_data;
    printf(" s%d:%"PRId64,whence,offset);
    if (whence==AVSEEK_SIZE)return p->seek_kind==0?103:AVERROR(ENOSYS);
    if (whence==SEEK_CUR)return 19;
    if (whence==SEEK_END)return p->seek_kind==2?AVERROR(EIO):102;
    return offset;
}
static int open_probe(URLContext *h,const char *url,int flags,AVDictionary **opts)
{
    const AVDictionaryEntry *row=NULL;
    while((row=av_dict_iterate(*opts,row)))printf(" %s=%s",row->key,row->value);
    if (!strcmp(url,"fail"))return AVERROR(ENOENT);
    if (!strcmp(url,"live"))h->is_streamed=1;
    av_dict_set(opts,"consumed",NULL,0);
    av_dict_set(opts,"remaining","yes",0);
    return 0;
}
static const URLProtocol probe={.name="probe",.url_read=read_probe,.url_write=write_probe,
                               .url_seek=seek_probe,.url_open2=open_probe,.default_whitelist="probe,file"};

static void transfers(void)
{
    static const int scripts[][12]={{1,2,3,AVERROR_EOF},{AVERROR(EINTR),2,AVERROR(EAGAIN),3,AVERROR_EOF},
        {0,0,3,AVERROR_EOF},{2,AVERROR(EIO)},{AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR_EOF},
        {AVERROR_EOF},{AVERROR(EINTR),AVERROR(EINTR),AVERROR(EINTR),AVERROR_EOF},
        {AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),
         AVERROR(EAGAIN),AVERROR(EAGAIN),3,AVERROR_EOF}};
    static const int lengths[]={4,5,4,2,3,1,4,10},rights[]={0,1,2,3,9,10,11},sizes[]={0,1,3,7};
    for(unsigned s=0;s<sizeof(lengths)/sizeof(*lengths);s++)
    for(unsigned f=0;f<sizeof(rights)/sizeof(*rights);f++)
    for(unsigned n=0;n<sizeof(sizes)/sizeof(*sizes);n++)
    for(int mode=0;mode<3;mode++)
    for(int early=0;early<2;early++) {
        Probe p={.script=scripts[s],.length=lengths[s],.interrupt_at=early?2:-1};
        URLContext h={.prot=&probe,.flags=rights[f],.max_packet_size=mode==2?3:0,.priv_data=&p,
                      .interrupt_callback={interrupt_probe,&p}};
        uint8_t bytes[]={11,12,13,14,15,16,17,18,19,20};
        printf("transfer %u/%u/%d/%d/%d",s,f,sizes[n],mode,early);
        int r=mode==0?ffurl_read2(&h,bytes,sizes[n]):mode==1?ffurl_read_complete(&h,bytes,sizes[n]):
                     ffurl_write2(&h,bytes,sizes[n]);
        printf(" =%d/%d",r,p.calls);for(unsigned i=0;i<sizeof(bytes);i++)printf("%02x",bytes[i]);puts("");
    }
    int eagain[]={AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),
                  AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN),AVERROR(EAGAIN)};
    Probe p={.script=eagain,.length=10,.interrupt_at=-1};uint8_t b=0;
    URLContext h={.prot=&probe,.flags=1,.priv_data=&p,.rw_timeout=1};
    printf("timeout");int r=ffurl_read2(&h,&b,1);printf(" =%d\n",r);
    for(int change=1;change<=3;change++) {
        p.calls=0;p.change=change;h.flags=1|(change==2?AVIO_FLAG_NONBLOCK:0);h.rw_timeout=0;
        printf("callback mode %d",change);r=ffurl_read2(&h,&b,1);printf(" =%d/%d\n",r,p.calls);
    }
    for (p.seek_kind=0;p.seek_kind<3;p.seek_kind++) {
        printf("size %d",p.seek_kind);int64_t z=ffurl_size(&h);printf(" =%"PRId64"\n",z);
        for(int i=0;i<3;i++) {
            printf("force %d",i);z=ffurl_seek2(&h,3,AVSEEK_FORCE|i);printf(" =%"PRId64"\n",z);
        }
    }
    URLProtocol empty={.name="empty"};h.prot=&empty;
    printf("no seek %"PRId64" %"PRId64"\n",ffurl_size(&h),ffurl_seek2(&h,0,SEEK_CUR));
}
static void connects(void)
{
    static const char *const urls[]={"normal","live","fail"},*const allows[]={NULL,"","probe","file,probe","file"},
                            *const denies[]={NULL,"","probe","file"};
    for(unsigned u=0;u<3;u++)for(unsigned a=0;a<5;a++)for(unsigned d=0;d<4;d++)for(int write=0;write<2;write++) {
        Probe p={0};URLContext h={.prot=&probe,.filename=(char *)urls[u],.flags=write?2:1,.priv_data=&p,
            .protocol_whitelist=av_strdup(allows[a]),.protocol_blacklist=av_strdup(denies[d])};
        AVDictionary *opts=NULL;av_dict_set(&opts,"consumed","one",0);
        printf("connect %s/%u/%u/%d",urls[u],a,d,write);
        int r=ffurl_connect(&h,&opts);
        printf(" =%d/%d/%d",r,h.is_connected,h.is_streamed);
        const AVDictionaryEntry *row=NULL;while((row=av_dict_iterate(opts,row)))printf(" %s=%s",row->key,row->value);
        puts("");av_dict_free(&opts);av_freep(&h.protocol_whitelist);av_freep(&h.protocol_blacklist);
    }
}
static void lookup(void)
{
    static const char *const names[]={"","file:","file:one","file","no scheme:/x","??key","not-found:test",
      "FILE:upper","subfile,,start,0,end,1,,:file:a","subfile,,start,2,,:.","subfile,|x|1||:x",
      "subfile,,bad,1,,:x","subfile,,start,1,x","subfile,","subfile,,","subfile+file:x","file+other:x",
      "async:","async+file:x","crypto+file:x","tcp:","tls:","dtls:","https:","data:,hello","123:x","C:/one",
      "//server/share","\\\\server\\share","file,,x,1,,:name"};
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);i++) {
        const char *found=avio_find_protocol_name(names[i]);printf("lookup %u %s\n",i,found?found:"-");
        for(int flags=1;flags<=3;flags++){
            URLContext *h=NULL;int r=ffurl_alloc(&h,names[i],flags,NULL);
            printf("alloc %u/%d %d %s %s\n",i,flags,r,h?h->prot->name:"-",h?h->filename:"-");ffurl_closep(&h);
        }
    }
    char long_name[240];memset(long_name,'x',sizeof(long_name));long_name[237]=':';long_name[238]='a';long_name[239]=0;
    printf("long %d\n",!!avio_find_protocol_name(long_name));
}
int main(void)
{
    av_log_set_level(AV_LOG_QUIET);lookup();connects();transfers();return 0;
}
