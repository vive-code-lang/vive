/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_rtmp.h>
typedef struct RTMPHandshake {
    URLContext *s;
    RTMPContext *rt;
    AVLFG random;
    uint8_t hello[1537],server[1537],challenge[1536],digest[32],signature[32];
} RTMPHandshake;
bool ff_vive_rtmp_hs_read(uint64_t ref,uint8_t *dst,size_t n,uint64_t *status)
{
    *status=ffurl_read_complete(((RTMPHandshake *)(uintptr_t)ref)->rt->stream,dst,n);
    return true;
}
bool ff_vive_rtmp_hs_write(uint64_t ref,const uint8_t *src,size_t n,uint64_t *status)
{
    *status=ffurl_write(((RTMPHandshake *)(uintptr_t)ref)->rt->stream,src,n);return true;
}
bool ff_vive_rtmp_hs_random(uint64_t ref,uint8_t *dst,size_t n,uint64_t secure)
{
    RTMPHandshake *j=(RTMPHandshake *)(uintptr_t)ref;
    if (secure) for(size_t i=0;i<n;i+=4) AV_WB32(dst+i,av_get_random_seed());
    else for(size_t i=0;i<n;i++) dst[i]=av_lfg_get(&j->random)>>24;
    return true;
}
bool ff_vive_rtmp_hs_notice(uint64_t ref,uint64_t event,uint64_t value)
{
    RTMPHandshake *j=(RTMPHandshake *)(uintptr_t)ref;
    static const char *const message[]={"Cannot write RTMP handshake request","Cannot read RTMP handshake response",NULL,"Server response validating failed","Signature mismatch","Unable to read handshake","RTMP protocol version mismatch","Unable to write answer - RTMP S0",NULL,"Unable to write answer","RTMP Handshake C1 Error","RTMP Handshake S1 Error","RTMP Handshake S2 Error","RTMP Handshake C2 Error","Erroneous C2 Message epoch does not match up with C1 epoch","Erroneous C2 Message random does not match up"};
    if (event==2) {
        av_log(j->s,AV_LOG_DEBUG,"Type answer %d\n",j->server[0]);
        av_log(j->s,AV_LOG_DEBUG,"Server version %d.%d.%d.%d\n",j->server[5],j->server[6],j->server[7],j->server[8]);
    } else if (event==8) av_log(j->rt,AV_LOG_ERROR,"Erroneous Message size %d not following standard\n",(int)value);
    else av_log(j->s,event>=14?AV_LOG_WARNING:AV_LOG_ERROR,"%s\n",message[event]);
    return true;
}
bool ff_vive_rtmp_hs_digest(uint64_t ref,uint64_t src,uint64_t start,uint64_t length,uint64_t gap,
                            uint64_t key,uint64_t key_at,uint64_t key_len,uint64_t out,uint64_t at,uint64_t *result)
{
    RTMPHandshake *j=(RTMPHandshake *)(uintptr_t)ref;
    uint8_t *dst[]={j->hello,j->server,j->challenge,j->digest,j->signature};
    const uint8_t *in[]={j->hello,j->server,j->challenge,j->digest,j->signature,rtmp_player_key,rtmp_server_key};
    *result=ff_rtmp_calc_digest(in[src]+start,length,gap,in[key]+key_at,key_len,dst[out]+at);
    return true;
}
bool ff_vive_rtmp_hs_encrypt(uint64_t ref,uint64_t stage,uint64_t value,uint64_t *result)
{
    *result=0;
#if CONFIG_FFRTMPCRYPT_PROTOCOL
    RTMPHandshake *j=(RTMPHandshake *)(uintptr_t)ref;
    switch(stage) {
    case 0:*result=ff_rtmpe_gen_pub_key(j->rt->stream,j->hello+1);break;
    case 1:*result=ff_rtmpe_compute_secret_key(j->rt->stream,j->server+1,j->hello+1,value);break;
    case 2:ff_rtmpe_encrypt_sig(j->rt->stream,j->signature,j->digest,value);break;
    case 3:ff_rtmpe_encrypt_sig(j->rt->stream,j->hello+1504,j->digest,value);break;
    case 4:*result=ff_rtmpe_update_keystream(j->rt->stream);break;
    }
#endif
    return true;
}
bool ff_vive_rtmp_hs_proof(uint64_t ref,uint64_t *result)
{
    RTMPHandshake *j=(RTMPHandshake *)(uintptr_t)ref;
    *result=rtmp_calc_swf_verification(j->s,j->rt,j->server+1505);return true;
}
static int rtmp_handshake(URLContext *s,RTMPContext *rt)
{
    RTMPHandshake j={.s=s,.rt=rt};uint64_t ret;
    av_log(s,AV_LOG_DEBUG,"Handshaking...\n");av_lfg_init(&j.random,0xDEADC0DE);
    return vive_rtmp_client_handshake((uintptr_t)&j,j.hello,sizeof(j.hello),j.server,sizeof(j.server),
                                      j.challenge,sizeof(j.challenge),j.digest,sizeof(j.digest),j.signature,sizeof(j.signature),
                                      rt->encrypted,rt->is_input,rt->swfsize,AVERROR(EIO),&ret) ? (int)ret:AVERROR_BUG;
}
static int rtmp_server_handshake(URLContext *s,RTMPContext *rt)
{
    RTMPHandshake j={.s=s,.rt=rt};uint64_t ret;
    return vive_rtmp_server_handshake((uintptr_t)&j,j.hello,1536,j.server,1536,j.challenge,1536,
                                      AVERROR(EIO),AVERROR(EINVAL),&ret) ? (int)ret:AVERROR_BUG;
}
