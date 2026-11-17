/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_schannel.h>

static int der_to_pem(const char *data,size_t size,const char *label,char *output,size_t capacity)
{
    DWORD count=0;
    if(!CryptBinaryToStringA((const BYTE *)data,size,CRYPT_STRING_BASE64|CRYPT_STRING_NOCRLF,NULL,&count)) {
        av_log(NULL,AV_LOG_ERROR,"CryptBinaryToString failed\n"); return AVERROR_EXTERNAL;
    }
    char *encoded=av_malloc(count);
    if(!encoded) return AVERROR(ENOMEM);
    int result=AVERROR_EXTERNAL;
    if(CryptBinaryToStringA((const BYTE *)data,size,CRYPT_STRING_BASE64|CRYPT_STRING_NOCRLF,encoded,&count)) {
        uint64_t rc;
        result=vive_url_schannel_pem((const uint8_t *)label,strlen(label),(const uint8_t *)encoded,count,
                                     (uint8_t *)output,capacity,AVERROR(ENOSPC),&rc)?(int)rc:AVERROR_BUG;
    } else av_log(NULL,AV_LOG_ERROR,"CryptBinaryToString failed\n");
    av_free(encoded);
    return result;
}
