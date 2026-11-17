/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Drive FFmpeg's Wincrypt DER/PEM boundary directly, independent of whether
 * the current SSPI provider implements persisted private keys. */
#include <stdio.h>
#include "config.h"
#include "libavformat/tls_schannel.c"

int main(void)
{
    uint8_t data[193];
    char result[512], *fingerprint;
    static const unsigned lengths[] = { 0, 1, 2, 3, 47, 48, 49, 95, 96, 97, 193 };
    static const unsigned capacities[] = { 0, 1, 7, 28, 63, 64, 65, 116, 184, 409 };
    for (unsigned i=0; i<sizeof(data); i++) data[i]=(uint8_t)(i*73 + 21);
    for (unsigned i=0; i<FF_ARRAY_ELEMS(lengths); i++) {
        size_t n=lengths[i];
        fingerprint=NULL;
        int ret=der_to_fingerprint((const char *)data,n,&fingerprint);
        printf("digest %u %d %s\n",(unsigned)n,ret,fingerprint?fingerprint:"-");
        av_free(fingerprint);
        for (unsigned j=0; j<FF_ARRAY_ELEMS(capacities); j++) {
            unsigned cap=capacities[j];
            memset(result,0x5a,sizeof(result));
            ret=der_to_pem((const char *)data,n,"CERTIFICATE",result,cap);
            printf("pem %u %u %d ",(unsigned)n,cap,ret);
            for (unsigned k=0; k<=cap; k++) printf("%02x",(uint8_t)result[k]);
            putchar('\n');
        }
    }
    return 0;
}
