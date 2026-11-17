/* SPDX-License-Identifier: LGPL-2.1-or-later
 * This file is included in libavformat/avio.c after the AVIO classes. */
#include "client_host.h"

struct AVIODirContext {
    URLContext *url_context;
};

typedef struct URLClient {
    URLContext *lower;
    URLContext *target;
    URLContext *listener;
    URLContext **accepted;
    AVIOContext **buffered;
    AVIOContext *stream;
    AVIODirContext **directory;
    AVIODirContext *dir;
    AVIODirEntry **entry;
    AVDictionary **options;
    const AVIOInterruptCB *interrupt;
    const char *name;
    const char *other_name;
    const char *allow;
    const char *deny;
    uint8_t *data;
    int flags;
    int **handles;
    int *handle_count;
} URLClient;

bool ff_vive_ctx_client_buffer(uint64_t ref, uint64_t n)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    return (j->data = av_malloc(n)) != NULL;
}
bool ff_vive_ctx_client_avio(uint64_t ref, uint64_t n)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    *j->buffered = avio_alloc_context(j->data, (int)n, j->lower->flags & AVIO_FLAG_WRITE,
                                      j->lower, ffurl_read2, ffurl_write2, ffurl_seek2);
    return *j->buffered != NULL;
}
bool ff_vive_ctx_client_drop_buffer(uint64_t ref)
{
    av_freep(&((URLClient *)(uintptr_t)ref)->data);
    return true;
}
bool ff_vive_ctx_client_copy_policy(uint64_t ref, uint64_t which)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    AVIOContext *s = *j->buffered;
    if (which) return (s->protocol_blacklist = av_strdup(j->lower->protocol_blacklist)) != NULL;
    return (s->protocol_whitelist = av_strdup(j->lower->protocol_whitelist)) != NULL;
}
bool ff_vive_ctx_client_discard(uint64_t ref)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    avio_closep(j->buffered);
    j->lower = NULL; /* The buffered context already owned and closed it. */
    return true;
}
bool ff_vive_ctx_client_ready(uint64_t ref, uint64_t seek)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    AVIOContext *s = *j->buffered;
    URLContext *h = j->lower;
    s->direct = h->flags & AVIO_FLAG_DIRECT;
    s->seekable = seek;
    s->max_packet_size = h->max_packet_size;
    s->min_packet_size = h->min_packet_size;
    if (h->prot) {
        s->read_pause = h->prot->url_read_pause;
        s->read_seek = h->prot->url_read_seek;
    }
    ffiocontext(s)->short_seek_get = ffurl_get_short_seek;
    s->av_class = &ff_avio_class;
    return true;
}
static int url_client_attach(URLClient *j)
{
    URLContext *h = j->lower;
    uint64_t result;
    unsigned policies = (h->protocol_whitelist != NULL) | ((h->protocol_blacklist != NULL) << 1);
    return vive_url_client_fdopen((uintptr_t)j, h->max_packet_size, h->flags, h->is_streamed,
                                  policies, h->prot && h->prot->url_read_seek, IO_BUFFER_SIZE,
                                  AVERROR(EINVAL), AVERROR(ENOMEM), &result) ? (int)result : AVERROR_BUG;
}
int ffio_fdopen(AVIOContext **sp, URLContext *h)
{
    URLClient j = {.lower = h, .buffered = sp};
    return url_client_attach(&j);
}

bool ff_vive_ctx_client_open_lower(uint64_t ref, uint64_t *status)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    *status = ffurl_open_whitelist(&j->lower, j->name, j->flags, j->interrupt, j->options,
                                   j->allow, j->deny, NULL);
    return true;
}
bool ff_vive_ctx_client_wrap(uint64_t ref, uint64_t *status)
{
    *status = url_client_attach((URLClient *)(uintptr_t)ref);
    return true;
}
bool ff_vive_ctx_client_close_lower(uint64_t ref, uint64_t which)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    ffurl_closep(which ? &j->target : &j->lower);
    return true;
}
int ffio_open_whitelist(AVIOContext **s, const char *url, int flags, const AVIOInterruptCB *cb,
                        AVDictionary **options, const char *allow, const char *deny)
{
    URLClient j = {.buffered=s, .name=url, .flags=flags, .interrupt=cb, .options=options,
                   .allow=allow, .deny=deny};
    uint64_t result;
    *s = NULL;
    return vive_url_client_open((uintptr_t)&j,&result) ? (int)result : AVERROR_BUG;
}
int avio_open2(AVIOContext **s, const char *url, int flags, const AVIOInterruptCB *cb, AVDictionary **options)
{
    return ffio_open_whitelist(s, url, flags, cb, options, NULL, NULL);
}
int avio_open(AVIOContext **s, const char *url, int flags)
{
    return avio_open2(s, url, flags, NULL, NULL);
}
bool ff_vive_ctx_client_close_buffered(uint64_t ref, uint64_t *error)
{
    URLClient *j = (URLClient *)(uintptr_t)ref;
    AVIOContext *s = j->stream;
    FFIOContext *ctx = ffiocontext(s);
    avio_flush(s);
    j->lower = s->opaque;
    s->opaque = NULL;
    av_freep(&s->buffer);
    if (s->write_flag)
        av_log(s, AV_LOG_VERBOSE, "Statistics: %"PRId64" bytes written, %d seeks, %d writeouts\n",
               ctx->bytes_written, ctx->seek_count, ctx->writeout_count);
    else
        av_log(s, AV_LOG_VERBOSE, "Statistics: %"PRId64" bytes read, %d seeks\n", ctx->bytes_read, ctx->seek_count);
    av_opt_free(s);
    *error = s->error;
    avio_context_free(&j->stream);
    return true;
}
bool ff_vive_ctx_client_close_owner(uint64_t ref, uint64_t *status)
{
    *status = ffurl_close(((URLClient *)(uintptr_t)ref)->lower);
    return true;
}
int avio_close(AVIOContext *s)
{
    URLClient j = {.stream=s};uint64_t result;
    return vive_url_client_close((uintptr_t)&j, s != NULL, &result) ? (int)result : AVERROR_BUG;
}
int avio_closep(AVIOContext **s)
{
    int ret = avio_close(*s);
    *s = NULL;
    return ret;
}

bool ff_vive_ctx_client_accept(uint64_t ref,uint64_t *status)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;
    *status=j->listener->prot->url_accept(j->listener,j->accepted);
    return true;
}
static int url_client_accept_context(URLClient *j, int wrap)
{
    uint64_t result;
    av_assert0(!*j->accepted);
    return vive_url_client_accept((uintptr_t)j, j->listener->prot->url_accept != NULL, wrap,
                                  AVERROR(EBADF), &result) ? (int)result : AVERROR_BUG;
}
int ffurl_accept(URLContext *s,URLContext **c)
{
    URLClient j={.listener=s,.accepted=c};
    return url_client_accept_context(&j,0);
}
int avio_accept(AVIOContext *s,AVIOContext **c)
{
    URLClient j={.listener=s->opaque,.buffered=c};
    j.accepted=&j.lower;
    return url_client_accept_context(&j,1);
}
bool ff_vive_ctx_client_handshake(uint64_t ref,uint64_t *status)
{
    URLContext *h=((URLClient *)(uintptr_t)ref)->lower;
    *status=h->prot->url_handshake(h);return true;
}
bool ff_vive_ctx_client_connected(uint64_t ref)
{
    ((URLClient *)(uintptr_t)ref)->lower->is_connected=1;return true;
}
int ffurl_handshake(URLContext *h)
{
    URLClient j={.lower=h};uint64_t result;
    return vive_url_client_handshake((uintptr_t)&j,h->prot->url_handshake!=NULL,&result)?(int)result:AVERROR_BUG;
}
int avio_handshake(AVIOContext *s) {return ffurl_handshake(s->opaque);}

bool ff_vive_ctx_client_alloc(uint64_t ref,uint64_t which,uint64_t flags,uint64_t *status)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;
    *status=ffurl_alloc(which?&j->target:&j->lower,which?j->other_name:j->name,flags,NULL);return true;
}
bool ff_vive_ctx_client_path_caps(uint64_t ref,uint64_t *check,uint64_t *move,uint64_t *erase,uint64_t *dir,uint64_t *options)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;const URLProtocol *p=j->lower->prot;
    *check=p->url_check!=NULL;*move=j->target && p==j->target->prot && p->url_move;
    *erase=p->url_delete!=NULL;*dir=p->url_open_dir && p->url_read_dir && p->url_close_dir;
    *options=j->options && p->priv_data_class;return true;
}
bool ff_vive_ctx_client_path_op(uint64_t ref,uint64_t op,uint64_t flags,uint64_t *status)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;URLContext *h=j->lower;
    switch(op){
    case 0:*status=h->prot->url_check(h,flags);break;
    case 1:*status=h->prot->url_move(h,j->target);break;
    case 2:*status=h->prot->url_delete(h);break;
    case 3:*status=ffurl_connect(h,NULL);break;
    case 4:*status=av_opt_set_dict(h->priv_data,j->options);break;
    case 5:*status=h->prot->url_open_dir(h);break;
    case 6:*status=h->prot->url_read_dir(h,j->entry);break;
    case 7:*status=h->prot->url_close_dir(h);break;
    }
    return true;
}
static int url_client_path_operation(const char *source,const char *dest,int op,int flags)
{
    URLClient j={.name=source,.other_name=dest};uint64_t result;
    return vive_url_client_path((uintptr_t)&j,op,flags,AVERROR(ENOSYS),&result)?(int)result:AVERROR_BUG;
}
int avio_check(const char *url,int flags) {return url_client_path_operation(url,NULL,0,flags);}
int ffurl_move(const char *source,const char *destination){return url_client_path_operation(source,destination,1,0);}
int ffurl_delete(const char *url){return url_client_path_operation(url,NULL,2,0);}
int ff_rename(const char *source,const char *dest,void *logctx)
{
    int ret=ffurl_move(source,dest);
    if(ret<0)av_log(logctx,AV_LOG_ERROR,"failed to rename file %s to %s: %s\n",source,dest,av_err2str(ret));
    return ret;
}

bool ff_vive_ctx_client_dir_alloc(uint64_t ref)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;
    return (j->dir=av_mallocz(sizeof(*j->dir)))!=NULL;
}
bool ff_vive_ctx_client_dir_release(uint64_t ref)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;
    av_freep(&j->dir);*j->directory=NULL;return true;
}
bool ff_vive_ctx_client_dir_commit(uint64_t ref)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;
    j->lower->is_connected=1;j->dir->url_context=j->lower;*j->directory=j->dir;return true;
}
void avio_free_directory_entry(AVIODirEntry **entry)
{
    if(entry && *entry){av_free((*entry)->name);av_freep(entry);}
}
bool ff_vive_ctx_client_free_entry(uint64_t ref)
{
    avio_free_directory_entry(((URLClient *)(uintptr_t)ref)->entry);return true;
}
int avio_open_dir(AVIODirContext **s,const char *url,AVDictionary **options)
{
    av_assert0(s);
    URLClient j={.directory=s,.name=url,.options=options};uint64_t result;
    return vive_url_client_dir_open((uintptr_t)&j,AVERROR(ENOMEM),AVERROR(ENOSYS),&result)?(int)result:AVERROR_BUG;
}
int avio_read_dir(AVIODirContext *s,AVIODirEntry **entry)
{
    URLClient j={.lower=s?s->url_context:NULL,.entry=entry};uint64_t result;
    return vive_url_client_dir_read((uintptr_t)&j,j.lower!=NULL,AVERROR(EINVAL),&result)?(int)result:AVERROR_BUG;
}
int avio_close_dir(AVIODirContext **s)
{
    av_assert0(s);
    URLClient j={.lower=*s?(*s)->url_context:NULL,.dir=*s,.directory=s};uint64_t result;
    return vive_url_client_dir_close((uintptr_t)&j,j.lower!=NULL,AVERROR(EINVAL),&result)?(int)result:AVERROR_BUG;
}

bool ff_vive_ctx_client_file_op(uint64_t ref,uint64_t op,uint64_t *status)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;URLContext *h=j->lower;
    switch(op){
    case 0:*status=h->prot->url_get_file_handle(h);break;
    case 1:*status=h->prot->url_get_multi_file_handle(h,j->handles,j->handle_count);break;
    case 2:*status=h->prot->url_get_short_seek(h);break;
    case 3:*status=h->prot->url_shutdown(h,j->flags);break;
    case 4:*status=j->interrupt->callback(j->interrupt->opaque);break;
    }
    return true;
}
bool ff_vive_ctx_client_alloc_handle(uint64_t ref)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;return (*j->handles=av_malloc(sizeof(**j->handles)))!=NULL;
}
bool ff_vive_ctx_client_save_handle(uint64_t ref,uint64_t value)
{
    URLClient *j=(URLClient *)(uintptr_t)ref;*j->handle_count=1;(*j->handles)[0]=value;return true;
}
static int url_client_file_operation(URLClient *j,int op)
{
    const URLProtocol *p=j->lower?j->lower->prot:NULL;
    unsigned caps=(p&&p->url_get_file_handle)|((p&&p->url_get_multi_file_handle)<<1)
                  |((p&&p->url_get_short_seek)<<2)|((p&&p->url_shutdown)<<3)|((j->interrupt&&j->interrupt->callback)<<4);
    uint64_t result;
    return vive_url_client_file((uintptr_t)j,op,caps,AVERROR(ENOSYS),AVERROR(ENOMEM),&result)?(int)result:AVERROR_BUG;
}
int ffurl_get_file_handle(URLContext *h){URLClient j={.lower=h};return url_client_file_operation(&j,0);}
int ffurl_get_multi_file_handle(URLContext *h,int **handles,int *count)
{URLClient j={.lower=h,.handles=handles,.handle_count=count};return url_client_file_operation(&j,1);}
int ffurl_get_short_seek(void *h){URLClient j={.lower=h};return url_client_file_operation(&j,2);}
int ffurl_shutdown(URLContext *h,int flags){URLClient j={.lower=h,.flags=flags};return url_client_file_operation(&j,3);}
int ff_check_interrupt(AVIOInterruptCB *cb){URLClient j={.interrupt=cb};return url_client_file_operation(&j,4);}
