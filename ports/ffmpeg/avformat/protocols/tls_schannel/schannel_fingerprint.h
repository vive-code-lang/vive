/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int der_to_fingerprint(const char *data,size_t size,char **fingerprint)
{
    uint8_t hash[32]; DWORD length=sizeof(hash);
    if(!CryptHashCertificate2(BCRYPT_SHA256_ALGORITHM,0,NULL,(const BYTE *)data,size,hash,&length)) {
        av_log(NULL,AV_LOG_ERROR,"CryptHashCertificate2 failed\n"); return AVERROR_EXTERNAL;
    }
    if(fingerprint) {
        uint64_t used;
        char *text=av_malloc(3 * length);
        if(!text) return AVERROR(ENOMEM);
        if(!vive_tls_fingerprint(hash,length,(uint8_t *)text,3*length,&used)) {
            av_free(text); return AVERROR_BUG;
        }
        *fingerprint=text;
    }
    return 0;
}
