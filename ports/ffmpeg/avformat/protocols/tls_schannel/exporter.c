/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavformat/tls.h"
#include "libavutil/log.h"

int main(int argc, char **argv)
{
    AVDictionary *opts=NULL;
    URLContext *h=NULL;
    char key[60]={0};
    av_log_set_level(AV_LOG_QUIET);
    av_dict_set(&opts,"tls_verify","0",0);
    av_dict_set(&opts,"use_srtp","1",0);
    av_dict_set(&opts,"mtu","0",0);
    int status=ffurl_open_whitelist(&h,argv[1],AVIO_FLAG_READ_WRITE,NULL,&opts,NULL,NULL,NULL);
    int exported=-1,transferred=-1;
    if(status>=0) {
        exported=ff_dtls_export_materials(h,key,sizeof(key));
        transferred=ffurl_write(h,(const uint8_t *)"application-data\n",17);
    }
    printf("open %d export %d write %d\n",status,exported,transferred);
    ffurl_closep(&h);
    av_dict_free(&opts);
    return 0;
}
