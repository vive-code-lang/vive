/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavformat/url.h"
#include "libavutil/log.h"

int main(int argc,char **argv)
{
    URLContext *a=NULL,*b=NULL;
    uint8_t x[3],y[3],z[3];
    av_log_set_level(AV_LOG_QUIET);
    if (ffurl_open_whitelist(&a,argv[1],AVIO_FLAG_READ,NULL,NULL,NULL,NULL,NULL)<0 ||
        ffurl_open_whitelist(&b,argv[2],AVIO_FLAG_READ,NULL,NULL,NULL,NULL,NULL)<0)return 2;
    if (ffurl_read_complete(a,x,3)!=3 || ffurl_read_complete(b,y,3)!=3)return 3;
    ffurl_closep(&b);
    if(ffurl_read_complete(a,z,3)!=3)return 4;
    ffurl_closep(&a);
    printf("%02x%02x%02x %02x%02x%02x %02x%02x%02x\n",x[0],x[1],x[2],y[0],y[1],y[2],z[0],z[1],z[2]);
    return 0;
}
