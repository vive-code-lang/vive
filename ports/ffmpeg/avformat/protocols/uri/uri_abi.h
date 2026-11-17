/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_uri.h>
#include "libavformat/internal.h"

int ff_url_join(char *buf,int size,const char *proto,const char *auth,const char *host,int port,const char *fmt,...)
{
    if(size<=0)return 0;
    int ipv6=0;
#if CONFIG_NETWORK && defined(AF_INET6)
    struct addrinfo hints={0},*ai;
    hints.ai_flags=AI_NUMERICHOST;
    if (!getaddrinfo(host,NULL,&hints,&ai)) {ipv6=ai->ai_family==AF_INET6;freeaddrinfo(ai);}
#endif
    uint64_t used;
    if (!vive_url_uri_join((const uint8_t *)proto,proto?strlen(proto):0,(const uint8_t *)auth,auth?strlen(auth):0,
                           (const uint8_t *)host,strlen(host),(uint8_t *)buf,size,proto!=NULL,port,ipv6,&used))
        return AVERROR_BUG;
    if (fmt) {
        va_list args;
        va_start(args,fmt);vsnprintf(buf+used,size-used,fmt,args);va_end(args);
        return (int)strlen(buf);
    }
    return (int)used;
}

int ff_url_decompose(URLComponents *uc,const char *url,const char *end)
{
    uint64_t good,a,user,host,port,path,query,frag;
    size_t len=end?(size_t)(end-url):strlen(url);
    if (!vive_url_uri_components((const uint8_t *)url,len,&good,&a,&user,&host,&port,&path,&query,&frag))
        return AVERROR_BUG;
    uc->url=uc->scheme=url;
    uc->authority=url+a;uc->userinfo=url+user;uc->host=url+host;
    if(!good)return AVERROR(EINVAL);
    uc->port=url+port;uc->path=url+path;uc->query=url+query;uc->fragment=url+frag;uc->end=url+len;
    return 0;
}

static int uri_resolve(char *out,size_t capacity,const char *base,size_t nb,const char *rel,size_t nr,int dos)
{
    uint64_t result;
    return vive_url_uri_resolve((const uint8_t *)base,nb,(const uint8_t *)rel,nr,(uint8_t *)out,capacity,
                                dos,AVERROR(EINVAL),AVERROR(ENOMEM),&result)?(int)result:AVERROR_BUG;
}

static int uri_overlaps(const char *src,size_t n,const char *dst,size_t cap)
{
    uintptr_t a=(uintptr_t)src,b=(uintptr_t)dst;
    return a<=b?b-a<n:a-b<cap;
}

/* A public caller may resolve into its base URL. Give the checked procedure
 * disjoint views. Ordinary FFmpeg URLs fit its existing MAX_URL_SIZE buffer. */
static int uri_resolve_in_place(char *buf,size_t size,const char *base,size_t nb,const char *rel,size_t nr,
                                int keep_base,int keep_rel,int dos)
{
    char local[MAX_URL_SIZE];
    const size_t left=keep_base?nb+1:0, right=keep_rel&&rel!=base?nr+1:0;
    char *scratch=left+right<=sizeof(local)?local:av_malloc(left+right);
    if (!scratch) {snprintf(buf,size,"invalid:truncated");return AVERROR(ENOMEM);}
    const char *original_base=base;
    if (keep_base) {memcpy(scratch,base,nb+1);base=scratch;}
    if (keep_rel) {
        if (rel==original_base)rel=base;
        else {memcpy(scratch+left,rel,nr+1);rel=scratch+left;}
    }
    int rc=uri_resolve(buf,size,base,nb,rel,nr,dos);
    if (scratch!=local)av_free(scratch);
    return rc;
}

int ff_make_absolute_url2(char *buf,int size,const char *base,const char *rel,int dos)
{
    if (size<=0)return AVERROR(ENOMEM);
    if(!base)base="";
    size_t nb=strlen(base),nr=strlen(rel);
    int left=uri_overlaps(base,nb+1,buf,size),right=uri_overlaps(rel,nr+1,buf,size);
    if (left||right)return uri_resolve_in_place(buf,size,base,nb,rel,nr,left,right,dos);
    return uri_resolve(buf,size,base,nb,rel,nr,dos);
}

int ff_make_absolute_url(char *buf,int size,const char *base,const char *rel)
{
    return ff_make_absolute_url2(buf,size,base,rel,HAVE_DOS_PATHS);
}
