/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only relink of the release libavfilter object. Only one of four jobs
   changes behavior. Success checks the production source under a renamed symbol. */
#include "transpose_api.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PARAMETERS const uint8_t *src,size_t sn,uint8_t *dst,size_t dn, \
    uint64_t width,uint64_t height,uint64_t first,uint64_t end,uint64_t unit, \
    uint64_t sp,uint64_t dp,uint64_t sr,uint64_t dr,uint64_t dir,uint64_t *written
bool vive_transpose_actual(PARAMETERS);

bool vive_transpose_slice(PARAMETERS)
{
    const char *mode=getenv("VIVE_TRANSPOSE_CONTROL");
    bool selected=mode && first==4 && end==8;
    if(selected) {
        fprintf(stderr,"controlled slice [%"PRIu64",%"PRIu64") %s\n",first,end,mode);
        if(!strcmp(mode,"refuse")) return false;
        if(!strcmp(mode,"short-view")) dn--;
    }
    bool ok=vive_transpose_actual(src,sn,dst,dn,width,height,first,end,unit,sp,dp,sr,dr,dir,written);
    if(ok && selected && !strcmp(mode,"short-count")) (*written)--;
    return ok;
}
