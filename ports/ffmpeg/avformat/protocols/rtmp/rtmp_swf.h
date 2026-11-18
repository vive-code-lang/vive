/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPSwf {
    URLContext *s;RTMPContext *rt;URLContext *file;uint8_t *input,*output;size_t input_size,output_size;
#if CONFIG_ZLIB
    z_stream stream;
    int active;
    uint8_t block[16384];
#endif
} RTMPSwf;
bool ff_vive_rtmp_swf_digest(uint64_t ref,const uint8_t *secret,size_t keylen,uint8_t *dst,size_t n,uint64_t *result)
{
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;*result=ff_rtmp_calc_digest(j->rt->swfhash,32,0,secret,keylen,dst);return true;
}
bool ff_vive_rtmp_swf_note(uint64_t ref,uint64_t event)
{
    URLContext *s=((RTMPSwf *)(uintptr_t)ref)->s;av_log(s,AV_LOG_ERROR,"%s\n",event?"Zlib is required for decompressing the SWF player file.":"Hash of the decompressed SWF file is not 32 bytes long.");return true;
}
static int rtmp_calc_swf_verification(URLContext *s,RTMPContext *rt,uint8_t *key)
{
    RTMPSwf j={.s=s,.rt=rt};uint64_t result;
    return vive_rtmp_swf_verification((uintptr_t)&j,key,32,rt->swfverification,sizeof(rt->swfverification),rt->swfhash_len,rt->swfsize,AVERROR(EINVAL),&result)?(int)result:AVERROR_BUG;
}
bool ff_vive_rtmp_swf_open(uint64_t ref,uint64_t *result)
{
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;URLContext *s=j->s;
    int ret=ffurl_open_whitelist(&j->file,j->rt->swfverify,AVIO_FLAG_READ,&s->interrupt_callback,NULL,s->protocol_whitelist,s->protocol_blacklist,s);
    if(ret<0)av_log(s,AV_LOG_ERROR,"Cannot open connection %s.\n",j->rt->swfverify);
    *result=ret;return true;
}
bool ff_vive_rtmp_swf_size(uint64_t ref,uint64_t *n){*n=ffurl_seek(((RTMPSwf *)(uintptr_t)ref)->file,0,AVSEEK_SIZE);return true;}
bool ff_vive_rtmp_swf_read(uint64_t ref,uint64_t n,uint64_t *result,uint64_t *compressed)
{
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;
    j->input_size=n;j->input=av_mallocz(n);*compressed=0;
    if(!j->input){*result=AVERROR(ENOMEM);return true;}
    *result=ffurl_read_complete(j->file,j->input,n);
    *compressed=n>=3&&!memcmp(j->input,"CWS",3);
    return true;
}
bool ff_vive_rtmp_swf_begin(uint64_t ref,uint64_t size,uint64_t *result)
{
#if CONFIG_ZLIB
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;
    j->output=av_memdup(j->input,8);if(!j->output){*result=AVERROR(ENOMEM);return true;}
    j->output[0]='F';j->output_size=8;
    j->stream.next_in=j->input+8;j->stream.avail_in=size-8;
    j->active=inflateInit(&j->stream)==Z_OK;*result=j->active?0:AVERROR_UNKNOWN;
#else
    *result=AVERROR(EINVAL);
#endif
    return true;
}
bool ff_vive_rtmp_swf_inflate(uint64_t ref,uint64_t *result,uint64_t *left)
{
#if CONFIG_ZLIB
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;
    j->stream.next_out=j->block;j->stream.avail_out=sizeof(j->block);
    *result=inflate(&j->stream,Z_NO_FLUSH);*left=j->stream.avail_out;
#else
    *result=AVERROR(EINVAL);*left=0;
#endif
    return true;
}
bool ff_vive_rtmp_swf_append(uint64_t ref,uint64_t n,uint64_t *result)
{
#if CONFIG_ZLIB
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;uint8_t *dst=av_realloc(j->output,j->output_size+n);
    if(!dst){*result=AVERROR(ENOMEM);return true;}
    j->output=dst;memcpy(j->output+j->output_size,j->block,n);j->output_size+=n;*result=0;
#else
    *result=AVERROR(EINVAL);
#endif
    return true;
}
bool ff_vive_rtmp_swf_save(uint64_t ref,uint64_t compressed,const uint8_t *key,size_t keylen,uint64_t *result)
{
    RTMPSwf *j=(RTMPSwf *)(uintptr_t)ref;uint8_t hash[32];
    int n=compressed?j->output_size:j->input_size;
    int ret=ff_rtmp_calc_digest(compressed?j->output:j->input,n,0,key,keylen,hash);
    if(ret>=0){av_opt_set_bin(j->rt,"rtmp_swfhash",hash,sizeof(hash),0);j->rt->swfsize=n;}
    *result=ret;return true;
}
static int rtmp_calc_swfhash(URLContext *s)
{
    RTMPSwf j={.s=s,.rt=s->priv_data};uint64_t result;
    bool ok=vive_rtmp_swf_file((uintptr_t)&j,CONFIG_ZLIB,AVERROR(EIO),AVERROR_INVALIDDATA,AVERROR(EINVAL),AVERROR_UNKNOWN,&result);
#if CONFIG_ZLIB
    if(j.active)inflateEnd(&j.stream);
#endif
    av_free(j.input);av_free(j.output);ffurl_close(j.file);return ok?(int)result:AVERROR_BUG;
}
