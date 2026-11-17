/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_URL_REGISTRY_LOCAL
#include VIVE_URL_REGISTRY_LOCAL
#else
#include <vive_url_registry.h>
#endif

typedef struct URLRegistryQuery {
    const char *patterns[3];
    const URLProtocol **result;
} URLRegistryQuery;

bool ff_vive_registry_record(uint64_t index,uint64_t *bits)
{
    const URLProtocol *p=url_protocols[index];
    *bits=(p->priv_data_class?1:0)|(p->url_read?2:0)|(p->url_write?4:0);
    return true;
}

bool ff_vive_registry_match(uint64_t ref,uint64_t index,uint64_t field,uint64_t *matches)
{
    URLRegistryQuery *q=(URLRegistryQuery *)(uintptr_t)ref;
    const char *name=url_protocols[index]->name,*pattern=q->patterns[field];
    if (!field)return vive_url_registry_equal((const uint8_t *)name,strlen(name),(const uint8_t *)pattern,strlen(pattern),matches);
    *matches=!!av_match_name(name,pattern);
    return true;
}

bool ff_vive_registry_put(uint64_t ref,uint64_t index,uint64_t output)
{
    ((URLRegistryQuery *)(uintptr_t)ref)->result[output]=url_protocols[index];return true;
}

static const URLProtocol *url_registry_next(void **cursor,unsigned wanted,int sticky)
{
    uint64_t index,next;
    if (!vive_url_registry_next((uintptr_t)*cursor,FF_ARRAY_ELEMS(url_protocols)-1,wanted,sticky,&index,&next))
        return NULL;
    *cursor=(void *)(uintptr_t)next;
    return url_protocols[index];
}

const AVClass *ff_urlcontext_child_class_iterate(void **iter)
{
    const URLProtocol *p=url_registry_next(iter,1,1);
    return p?p->priv_data_class:NULL;
}

const char *avio_enum_protocols(void **opaque,int output)
{
    const URLProtocol *p=url_registry_next(opaque,output?4:2,0);
    return p?p->name:NULL;
}

const AVClass *avio_protocol_get_class(const char *name)
{
    URLRegistryQuery q={.patterns={name}};uint64_t i;
    return vive_url_registry_class((uintptr_t)&q,FF_ARRAY_ELEMS(url_protocols)-1,&i)&&url_protocols[i]
           ?url_protocols[i]->priv_data_class:NULL;
}

const URLProtocol **ffurl_get_protocols(const char *allow,const char *deny)
{
    URLRegistryQuery q={.patterns={NULL,allow,deny}};
    q.result=av_calloc(FF_ARRAY_ELEMS(url_protocols),sizeof(*q.result));
    if (q.result&&!vive_url_registry_filter((uintptr_t)&q,FF_ARRAY_ELEMS(url_protocols)-1,allow&&*allow,deny&&*deny))
        av_freep(&q.result);
    return q.result;
}
