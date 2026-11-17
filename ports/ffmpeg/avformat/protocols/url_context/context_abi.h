/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after FFmpeg's URL and AVIO class definitions in avio.c. */
#ifdef VIVE_URL_CONTEXT_LOCAL
#include VIVE_URL_CONTEXT_LOCAL
#else
#include <vive_url_context.h>
#endif

typedef struct ViveURLContextJob {
    URLContext *h, **out, *parent;
    const URLProtocol *protocol;
    const char *name, *lists[2];
    int flags;
    const AVIOInterruptCB *interrupt;
    AVDictionary **options;
} ViveURLContextJob;

static const char *const vive_url_list_keys[]={"protocol_whitelist","protocol_blacklist"};

bool ff_vive_ctx_candidates(uint64_t job,uint64_t *table)
{
    *table=(uintptr_t)ffurl_get_protocols(NULL,NULL);
    return true;
}
bool ff_vive_ctx_candidate(uint64_t table,uint64_t index,uint64_t *entry,uint64_t *nested)
{
    const URLProtocol *p=((const URLProtocol *const *)(uintptr_t)table)[index];
    *entry=(uintptr_t)p;*nested=p?!!(p->flags&URL_PROTOCOL_FLAG_NESTED_SCHEME):0;
    return true;
}
bool ff_vive_ctx_equal_scheme(uint64_t arg,uint64_t entry,uint64_t file,uint64_t length,uint64_t *same)
{
    const char *url=((ViveURLContextJob *)(uintptr_t)arg)->name;
    const char *name=((const URLProtocol *)(uintptr_t)entry)->name;
    *same=file?!strcmp(name,"file"):(strlen(name)==length&&!memcmp(name,url,length));
    return true;
}
bool ff_vive_ctx_drop_table(uint64_t table) { av_free((void *)(uintptr_t)table);return true; }
bool ff_vive_ctx_missing_tls(uint64_t job)
{
    av_log(NULL,AV_LOG_WARNING,"https or dtls protocol not found, recompile FFmpeg with "
                               "openssl, gnutls or securetransport enabled.\n");return true;
}
bool ff_vive_ctx_inline(uint64_t arg,uint64_t start,uint64_t middle,uint64_t end,uint64_t *result)
{
    URLContext *h=((ViveURLContextJob *)(uintptr_t)arg)->h;char *name=h->filename;
    char separator=name[middle];name[middle]=name[end]=0;
    int ret=av_opt_set(h->priv_data,name+start,name+middle+1,0);
    if (ret==AVERROR_OPTION_NOT_FOUND)av_log(h,AV_LOG_ERROR,"Key '%s' not found.\n",name+start);
    name[middle]=name[end]=separator;*result=ret;return true;
}
bool ff_vive_ctx_trim_options(uint64_t arg,uint64_t at,uint64_t from)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    char *s=j->h->filename;
    memmove(s+at,s+from,strlen(s+from)+1);return true;
}

static const URLProtocol *url_find_protocol(const char *filename)
{
    ViveURLContextJob j={.name=filename};uint64_t found=0;
    return vive_url_context_lookup((uintptr_t)&j,(const uint8_t *)filename,strlen(filename),
                                   is_dos_path(filename),&found)?(const URLProtocol *)(uintptr_t)found:NULL;
}
const char *avio_find_protocol_name(const char *url)
{
    const URLProtocol *p=url_find_protocol(url);return p?p->name:NULL;
}

bool ff_vive_ctx_capabilities(uint64_t arg,uint64_t *bits)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    const URLProtocol *p=j->protocol?j->protocol:j->h->prot;
    *bits=(p->url_read?1:0)|(p->url_write?2:0)|(p->priv_data_size?8:0)|
          (p->priv_data_class?16:0)|(p->url_close?32:0)|(p->url_open2?64:0);
#if CONFIG_NETWORK
    if (p->flags&URL_PROTOCOL_FLAG_NETWORK)*bits|=4;
#endif
    return true;
}
bool ff_vive_ctx_net_init(uint64_t *ok)
{
#if CONFIG_NETWORK
    *ok=ff_network_init();
#else
    *ok=1;
#endif
    return true;
}
bool ff_vive_ctx_net_close(uint64_t job)
{
#if CONFIG_NETWORK
    ff_network_close();
#endif
    return true;
}
bool ff_vive_ctx_storage(uint64_t arg,uint64_t private_area,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;URLContext *h=j->h;
    if (!private_area) {
        size_t length=strlen(j->name)+1;
        h=av_mallocz(sizeof(*h)+length);
        if (h) {
            h->av_class=&url_context_class;h->filename=(char *)(h+1);
            memcpy(h->filename,j->name,length);h->prot=j->protocol;h->flags=j->flags;
            if (j->interrupt)h->interrupt_callback=*j->interrupt;
        }
        *j->out=j->h=h;*result=h?0:AVERROR(ENOMEM);
    } else {
        h->priv_data=av_mallocz(h->prot->priv_data_size);
        if (h->priv_data&&h->prot->priv_data_class) {
            *(const AVClass **)h->priv_data=h->prot->priv_data_class;
            av_opt_set_defaults(h->priv_data);
        }
        *result=h->priv_data?0:AVERROR(ENOMEM);
    }
    return true;
}
bool ff_vive_ctx_dispose(uint64_t arg,uint64_t part)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    switch (part) {
    case 0: av_opt_free(j->h->priv_data);break;
    case 1: av_freep(&j->h->priv_data);break;
    case 2: av_opt_free(j->h);break;
    case 3: av_freep(j->out);j->h=NULL;break;
    }
    return true;
}
bool ff_vive_ctx_notice(uint64_t arg,uint64_t event)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;URLContext *h=j->h;
    const URLProtocol *p=j->protocol?j->protocol:h->prot;
    switch (event) {
    case 0:case 1: av_log(NULL,AV_LOG_ERROR,"Impossible to open the '%s' protocol for %s\n",p->name,event?"writing":"reading");break;
    case 2: av_log(h,AV_LOG_ERROR,"Error parsing options string %s\n",h->filename+strlen(p->name));break;
    case 3: av_log(h,AV_LOG_ERROR,"Protocol '%s' not on whitelist '%s'!\n",p->name,h->protocol_whitelist);break;
    case 4: av_log(h,AV_LOG_ERROR,"Protocol '%s' on blacklist '%s'!\n",p->name,h->protocol_blacklist);break;
    case 5: av_log(h,AV_LOG_DEBUG,"Setting default whitelist '%s'\n",p->default_whitelist);break;
    case 6: av_log(h,AV_LOG_DEBUG,"No default whitelist set\n");break;
    }
    return true;
}
int ffurl_alloc(URLContext **out,const char *name,int flags,const AVIOInterruptCB *interrupt)
{
    const URLProtocol *p=url_find_protocol(name);
    ViveURLContextJob j={.out=out,.protocol=p,.name=name,.flags=flags,.interrupt=interrupt};
    uint64_t ret;*out=NULL;
    if (!p)return AVERROR_PROTOCOL_NOT_FOUND;
    return vive_url_context_create((uintptr_t)&j,(const uint8_t *)name,strlen(name),
                                   (const uint8_t *)p->name,strlen(p->name),flags,
                                   AVERROR(EIO),AVERROR(EINVAL),&ret)?(int)ret:AVERROR_BUG;
}
bool ff_vive_ctx_alloc(uint64_t arg,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    *result=ffurl_alloc(j->out,j->name,j->flags,j->interrupt);j->h=*j->out;return true;
}
bool ff_vive_ctx_options(uint64_t arg,uint64_t action,uint64_t which,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;URLContext *h=j->h;
    const char *key=vive_url_list_keys[which];int r=0;
    switch (action) {
    case 0: h->protocol_whitelist=av_strdup(h->prot->default_whitelist);r=h->protocol_whitelist?0:AVERROR(ENOMEM);break;
    case 1: r=av_dict_set(j->options,key,which?h->protocol_blacklist:h->protocol_whitelist,0);break;
    case 2: r=av_dict_set(j->options,key,NULL,0);break;
    case 3: r=av_opt_copy(h,j->parent);break;
    case 4: r=av_opt_set_dict(which?h->priv_data:(void *)h,j->options);break;
    case 5: r=av_dict_set(j->options,key,j->lists[which],0);break;
    case 6:
        for (int i=0;i<2;i++) {
            const AVDictionaryEntry *e=av_dict_get(*j->options,vive_url_list_keys[i],NULL,0);
            av_assert0(!j->lists[i]||!e||!strcmp(j->lists[i],e->value));
        }
        break;
    }
    *result=r;return true;
}
bool ff_vive_ctx_connect_flags(uint64_t arg,uint64_t *allow,uint64_t *deny,uint64_t *fallback,
                               uint64_t *seek,uint64_t *streamed)
{
    URLContext *h=((ViveURLContextJob *)(uintptr_t)arg)->h;
    *allow=!!h->protocol_whitelist;*deny=!!h->protocol_blacklist;*fallback=!!h->prot->default_whitelist;
    *seek=!!(h->flags&AVIO_FLAG_WRITE)||!strcmp(h->prot->name,"file");*streamed=h->is_streamed;return true;
}
bool ff_vive_ctx_matches(uint64_t arg,uint64_t which,uint64_t *yes)
{
    URLContext *h=((ViveURLContextJob *)(uintptr_t)arg)->h;
    *yes=av_match_list(h->prot->name,which?h->protocol_blacklist:h->protocol_whitelist,',')>0;return true;
}
bool ff_vive_ctx_open_protocol(uint64_t arg,uint64_t extended,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;URLContext *h=j->h;
    *result=extended?h->prot->url_open2(h,h->filename,h->flags,j->options):
                     h->prot->url_open(h,h->filename,h->flags);return true;
}
bool ff_vive_ctx_mark(uint64_t arg,uint64_t which)
{
    URLContext *h=((ViveURLContextJob *)(uintptr_t)arg)->h;
    if (which)h->is_streamed=1;else h->is_connected=1;return true;
}
bool ff_vive_ctx_test_seek(uint64_t arg,uint64_t *result)
{
    *result=ffurl_seek(((ViveURLContextJob *)(uintptr_t)arg)->h,0,SEEK_SET);return true;
}
bool ff_vive_ctx_connect(uint64_t arg,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    *result=ffurl_connect(j->h,j->options);return true;
}
int ffurl_connect(URLContext *h,AVDictionary **options)
{
    AVDictionary *temp=NULL;ViveURLContextJob j={.h=h,.options=options?options:&temp};uint64_t ret;
    for (int i=0;i<2;i++) {
        const AVDictionaryEntry *e=av_dict_get(*j.options,vive_url_list_keys[i],NULL,0);
        const char *v=i?h->protocol_blacklist:h->protocol_whitelist;
        av_assert0(!e||(v&&!strcmp(v,e->value)));
    }
    bool ok=vive_url_context_connect((uintptr_t)&j,AVERROR(EINVAL),&ret);
    av_dict_free(&temp);return ok?(int)ret:AVERROR_BUG;
}
int ffurl_open_whitelist(URLContext **out,const char *name,int flags,const AVIOInterruptCB *interrupt,
                         AVDictionary **options,const char *allow,const char *deny,URLContext *parent)
{
    AVDictionary *temp=NULL;ViveURLContextJob j={.out=out,.name=name,.flags=flags,.interrupt=interrupt,
        .options=options?options:&temp,.lists={allow,deny},.parent=parent};uint64_t ret;
    bool ok=vive_url_context_open((uintptr_t)&j,!!parent,!!options,&ret);
    av_dict_free(&temp);return ok?(int)ret:AVERROR_BUG;
}
bool ff_vive_ctx_close_protocol(uint64_t arg,uint64_t *result)
{
    URLContext *h=((ViveURLContextJob *)(uintptr_t)arg)->h;*result=h->prot->url_close(h);return true;
}
bool ff_vive_ctx_close(uint64_t arg,uint64_t *result)
{
    ViveURLContextJob *j=(ViveURLContextJob *)(uintptr_t)arg;
    *result=ffurl_closep(j->out);j->h=NULL;return true;
}
int ffurl_closep(URLContext **out)
{
    ViveURLContextJob j={.h=*out,.out=out};uint64_t ret;
    if (!j.h)return 0;
    return vive_url_context_close((uintptr_t)&j,j.h->is_connected,&ret)?(int)ret:AVERROR_BUG;
}
int ffurl_close(URLContext *h) { return ffurl_closep(&h); }
