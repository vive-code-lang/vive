/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/avio_internal.h"
#include "libavformat/internal.h"
#include "libavformat/url.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

typedef struct Probe { int close_code, closed, step; } Probe;
static int close_probe(URLContext *h)
{
    Probe *p=h->priv_data;p->closed++;return p->close_code;
}
static int write_probe(URLContext *h,const uint8_t *data,int n) { return AVERROR(EPIPE); }
static int pause_probe(void *h,int pause) { return pause + 9; }
static int64_t seek_time(void *h,int stream,int64_t stamp,int flags) { return stamp+1; }
static int handle_probe(URLContext *h) { return -7; }
static int handles_probe(URLContext *h,int **fds,int *n)
{
    *fds=av_malloc(2*sizeof(**fds));(*fds)[0]=3;(*fds)[1]=17;*n=2;return 11;
}
static int shake_probe(URLContext *h)
{
    Probe *p=h->priv_data;return p->step++==0 ? 2 : p->step==2 ? AVERROR(EAGAIN) : 0;
}
static int accept_ok(URLContext *h,URLContext **child)
{
    return ffurl_alloc(child,"file:accepted",AVIO_FLAG_READ,NULL);
}
static int directory_error(URLContext *h,AVIODirEntry **out)
{
    *out=ff_alloc_dir_entry();
    (*out)->name=av_strdup("temporary");
    return AVERROR(EACCES);
}
static int directory_close(URLContext *h) { return AVERROR(EIO); }
static int interrupt(void *context) { return *(int *)context; }
static int shutdown_probe(URLContext *h,int flags) { return flags+10; }
static int short_probe(URLContext *h) { return 71; }
static int unsupported_accept(URLContext *h,URLContext **c) { return AVERROR(EINTR); }
static const URLProtocol file_ops={.name="probe",.url_get_file_handle=handle_probe,.url_get_short_seek=short_probe,.url_shutdown=shutdown_probe,.url_handshake=shake_probe,.url_accept=unsupported_accept,.url_read_pause=pause_probe,.url_read_seek=seek_time,.url_write=write_probe,.url_close=close_probe};
static const URLProtocol multi_ops={.name="multi",.url_get_multi_file_handle=handles_probe};
static const URLProtocol no_ops={.name="none"};
static const URLProtocol accept_ops={.name="accept",.url_accept=accept_ok};
static const URLProtocol bad_directory={.name="dir",.url_read_dir=directory_error,.url_close_dir=directory_close};

static void files(const char *root)
{
    char source[1024],dest[1024];snprintf(source,sizeof(source),"%s/alpha",root);snprintf(dest,sizeof(dest),"%s/beta",root);
    AVIOContext *s=NULL;int code=avio_open(&s,source,AVIO_FLAG_WRITE);
    printf("open writer %d\n",code);
    if (code>=0) { avio_write(s,(const uint8_t *)"packet",6);printf("close writer %d\n",avio_closep(&s)); }
    printf("permission %d %d\n",avio_check(source,AVIO_FLAG_READ_WRITE),avio_check("data:,this",AVIO_FLAG_READ));
    printf("move cross %d new %d\n",ffurl_move(source,"data:,impossible"),avio_check(dest,AVIO_FLAG_READ));
    code=ff_rename(source,dest,NULL);printf("rename %d\n",code);
    code=ffio_open_whitelist(&s,dest,AVIO_FLAG_READ|AVIO_FLAG_DIRECT,NULL,NULL,"file","http");
    if(code>=0){
        uint8_t bytes[6];int n=avio_read(s,bytes,sizeof(bytes));
        printf("opened %d %d %d %s %s %.*s\n",s->direct,s->seekable,n,s->protocol_whitelist,s->protocol_blacklist,n,bytes);
        avio_closep(&s);
    }
    AVIODirContext *dir=NULL;
    printf("dir %d\n",avio_open_dir(&dir,root,NULL));
    AVIODirEntry *entry=NULL;
    while(dir && avio_read_dir(dir,&entry)>=0 && entry){printf("entry %s\n",entry->name);avio_free_directory_entry(&entry);}
    if(dir){printf("closedir %d\n",avio_close_dir(&dir));}
    printf("dir invalid %d %d %d\n",avio_read_dir(NULL,&entry),avio_close_dir(&dir),avio_open_dir(&dir,"data:,x",NULL));
    printf("delete data %d\n",ffurl_delete("data:,x"));printf("delete real %d\n",ffurl_delete(dest));
    printf("delete missing %d\n",ffurl_delete(dest));
    printf("open forbidden %d\n",ffio_open_whitelist(&s,source,AVIO_FLAG_READ,NULL,NULL,"http",NULL));
    printf("null close %d\n",avio_closep(&s));
}
static void table(void)
{
    Probe p={0};URLContext h={.priv_data=&p,.prot=&file_ops};URLContext *child=NULL;
    for(int i=0;i<3;i++){int r=ffurl_handshake(&h);printf("hs %d %d\n",r,h.is_connected);}
    int value=19;AVIOInterruptCB cb={interrupt,&value};
    printf("interrupt %d %d\n",ff_check_interrupt(&cb),ff_check_interrupt(NULL));
    printf("func %d %d %d %d\n",ffurl_get_short_seek(&h),ffurl_shutdown(&h,2),ffurl_get_file_handle(&h),ffurl_accept(&h,&child));
    AVIOContext buffered={.opaque=&h};AVIOContext *accepted=NULL;
    printf("wrapped-handshake %d accept %d\n",avio_handshake(&buffered),avio_accept(&buffered,&accepted));
    const URLProtocol *tables[]={&file_ops,&multi_ops,&no_ops,NULL};
    for(int i=0;i<4;i++){
        h.prot=tables[i];int *fds=NULL,n=0;
        int r=ffurl_get_multi_file_handle(&h,&fds,&n);
        printf("files %d %d %d %d\n",r,n,n?fds[0]:0,n>1?fds[1]:0);av_free(fds);
    }
    h.prot=&no_ops;h.is_connected=0;
    int r=ffurl_handshake(&h);printf("no handshake %d %d %d\n",r,h.is_connected,ffurl_accept(&h,&child));
    printf("null ops %d %d %d\n",ffurl_get_file_handle(NULL),ffurl_get_short_seek(NULL),ffurl_shutdown(NULL,2));
    h.prot=&accept_ops;
    int ar=avio_accept(&buffered,&accepted);
    printf("accepted %d %d %d\n",ar,ar==0&&accepted!=NULL,ar==0?accepted->buffer_size:0);
    if(accepted)avio_closep(&accepted);
    URLContext *childdir=av_mallocz(sizeof(*childdir));
    childdir->prot=&bad_directory;
    /* AVIODirContext stores the private URL pointer as its only ABI field. */
    AVIODirContext *bad=av_malloc(sizeof(childdir));
    memcpy(bad,&childdir,sizeof(childdir));
    AVIODirEntry *entry=NULL;
    int er=avio_read_dir(bad,&entry);
    int closed=avio_close_dir(&bad);
    printf("partial directory %d %d %d %d\n",er,entry==NULL,closed,bad==NULL);
}
static void buffering(const char *filename)
{
    for(int i=0;i<3;i++){
        URLContext *h=NULL;AVIOContext *s=NULL;Probe p={.close_code=i==2?AVERROR(ENOSPC):0};
        ffurl_alloc(&h,filename,i==0?AVIO_FLAG_READ:AVIO_FLAG_WRITE,NULL);
        av_freep(&h->priv_data);h->priv_data=&p;h->prot=&file_ops;h->is_streamed=i==0;h->is_connected=1;
        h->max_packet_size=19;h->min_packet_size=7;
        int r=ffio_fdopen(&s,h);
        printf("buffer %d %d %d %d %d %d\n",r,s->buffer_size,s->min_packet_size,s->max_packet_size,s->seekable,s->read_pause(s->opaque,1));
        if(i)avio_w8(s,1);
        else s->error=AVERROR(EILSEQ);
        printf("close result %d\n",avio_closep(&s));
    }
    URLContext h={.prot=&no_ops,.max_packet_size=INT_MAX,.flags=AVIO_FLAG_READ,.is_streamed=1};AVIOContext *s=NULL;
    printf("overflow %d\n",ffio_fdopen(&s,&h));
}
int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);files(argv[1]);table();buffering(argv[1]);return 0;
}
