/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"

int main(int argc,char **argv)
{
    char url[4096];FILE *config=fopen(argv[1],"r");
    if(!config||!fgets(url,sizeof(url),config))return 2;
    fclose(config);url[strcspn(url,"\r\n")]=0;
    av_log_set_level(AV_LOG_QUIET);
    AVDictionary *opts=NULL;URLContext *h=NULL;
    av_dict_set(&opts,"exchange",argv[3],0);av_dict_set(&opts,"routing_key",argv[4],0);
    av_dict_set(&opts,"rw_timeout","350000",0);
    av_dict_set(&opts,"connection_timeout","1000000",0);
    int reading=!strcmp(argv[2],"read");
    if(!reading)av_dict_set(&opts,"delivery_mode",argv[5],0);
    int status=ffurl_open_whitelist(&h,url,reading?AVIO_FLAG_READ:AVIO_FLAG_WRITE,NULL,&opts,NULL,NULL,NULL);
    av_dict_free(&opts);
    printf("open %d\n",status);fflush(stdout);
    if(status<0)return 0;
    if(reading){
        int count=atoi(argv[5]),width=atoi(argv[6]);uint8_t *buf=malloc(width+1);
        for(int i=0;i<count;i++){
            if(getchar()==EOF)return 2;
            int n=h->prot->url_read(h,buf,width);
            printf("read %d",n);
            for(int k=0;k<n;k++)printf(" %02x",buf[k]);
            putchar('\n');fflush(stdout);
        }
        free(buf);
    }else{
        const uint8_t *src=(uint8_t *)argv[6];
        printf("write %d\n",h->prot->url_write(h,src,strlen((char *)src)));
    }
    printf("close %d\n",ffurl_closep(&h));fflush(stdout);return 0;
}
