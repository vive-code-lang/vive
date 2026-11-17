/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPAuth {
    URLContext *s;RTMPContext *rt;const char *desc,*value[11];
    char mode[15],query[300],hash[2][33],nonce[10];struct AVMD5 *md5;
    size_t written;
} RTMPAuth;
bool ff_vive_rtmp_auth_mode(uint64_t ref,uint64_t at,uint64_t size)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;memcpy(j->mode,j->desc+at,size);j->mode[size]=0;return true;
}
bool ff_vive_rtmp_auth_note(uint64_t ref,uint64_t event,uint64_t at)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;
    const char *msgs[]={"Unknown connect error (unsupported authentication method?)","No credentials set","Incorrect username/password","Incorrect username","Authentication failed","No auth parameters found"};
    if(event<6)av_log(j->s,AV_LOG_ERROR,"%s\n",msgs[event]);
    else av_log(j->s,event==6?AV_LOG_INFO:AV_LOG_WARNING,event==6?"Ignoring unsupported var %s\n":"Variable %s has NULL value\n",j->query+at);
    return true;
}
bool ff_vive_rtmp_auth_field(uint64_t ref,uint64_t key,uint64_t pos)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;j->value[key]=j->query+pos;return true;
}
bool ff_vive_rtmp_auth_data(uint64_t ref,uint64_t *opaque,uint64_t *challenge,uint64_t *nonce)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;*opaque=j->value[3]!=NULL;*challenge=j->value[4]!=NULL;*nonce=j->value[5]!=NULL;return true;
}
bool ff_vive_rtmp_auth_setup(uint64_t ref,uint64_t *status)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;
    j->md5=av_md5_alloc();*status=j->md5?0:AVERROR(ENOMEM);
    if(j->md5)snprintf(j->nonce,sizeof(j->nonce),"%08x",av_get_random_seed());
    return true;
}
bool ff_vive_rtmp_auth_md5(uint64_t ref,uint64_t op,uint64_t key)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;uint8_t hash[16];
    if(op==0)av_md5_init(j->md5);
    else {
        av_md5_final(j->md5,hash);
        if(op==1)av_base64_encode(j->hash[key-6],sizeof(j->hash[0]),hash,sizeof(hash));
        else ff_data_to_hex(j->hash[key-6],hash,sizeof(hash),1);
    }
    return true;
}
bool ff_vive_rtmp_auth_literal(uint64_t ref,uint64_t output,const uint8_t *text,size_t n)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;
    if(output) {
        n=FFMIN(n,sizeof(j->rt->auth_params)-1-j->written);
        if(n)memcpy(j->rt->auth_params+j->written,text,n);
        j->written+=n;j->rt->auth_params[j->written]=0;
    } else av_md5_update(j->md5,text,n);
    return true;
}
bool ff_vive_rtmp_auth_value(uint64_t ref,uint64_t output,uint64_t key)
{
    RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;const char *s=j->value[key];
    return ff_vive_rtmp_auth_literal(ref,output,(const uint8_t *)s,strlen(s));
}
bool ff_vive_rtmp_auth_reset(uint64_t ref){RTMPAuth *j=(RTMPAuth *)(uintptr_t)ref;j->written=0;j->rt->auth_params[0]=0;return true;}
bool ff_vive_rtmp_auth_complete(uint64_t ref){((RTMPAuth *)(uintptr_t)ref)->rt->auth_tried=1;return true;}
static int handle_connect_error(URLContext *s,const char *desc)
{
    RTMPContext *rt=s->priv_data;RTMPAuth j={.s=s,.rt=rt,.desc=desc};uint64_t status;
    const char *fields[]={j.mode,"","",NULL,NULL,NULL,j.hash[0],j.hash[1],j.nonce,rt->password,rt->username};
    memcpy(j.value,fields,sizeof(fields));
    bool ok=vive_rtmp_authenticate((uintptr_t)&j,(const uint8_t *)desc,strlen(desc),(const uint8_t *)rt->app,zstrlen(rt->app),
                                   (uint8_t *)j.query,sizeof(j.query),rt->username[0]!=0,rt->password[0]!=0,rt->auth_tried,AVERROR_UNKNOWN,&status);
    av_free(j.md5);return ok?(int)status:AVERROR_BUG;
}
