/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/mms.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1], "header")) {
        MMSContext m = { .asf_packet_len=19 };
        size_t n = strtoul(argv[2],NULL,10);
        m.asf_header=av_malloc(n);
        m.asf_header_size=(int)n;
        if (n && fread(m.asf_header,1,n,stdin)!=n) return 2;
        int status=ff_mms_asf_header_parser(&m);
        printf("header %d packet %d streams %d",status,m.asf_packet_len,m.stream_num);
        for (int i=0;i<m.stream_num;i++) printf(" %d",m.streams[i].id);
        puts("");
        av_free(m.streams);av_free(m.asf_header);
        return 0;
    }
    URLContext *h=NULL;
    int status=ffurl_open_whitelist(&h,argv[1],AVIO_FLAG_READ,NULL,NULL,NULL,NULL,NULL);
    printf("open %d\n",status);
    if (status<0)return 0;
    for (int i=2;i<argc;i++) {
        int64_t n=strtoll(argv[i]+1,NULL,10);
        if (argv[i][0]=='r') {
            uint8_t *data=av_malloc(n+1);
            int got=h->prot->url_read(h,data,(int)n);
            printf("read %d ",got);
            for (int j=0;j<got;j++)printf("%02x",data[j]);
            puts("");av_free(data);
        } else if (argv[i][0]=='t') {
            printf("time %"PRId64"\n",h->prot->url_read_seek(h,-1,n,0));
        } else {
            printf("seek %"PRId64"\n",ffurl_seek(h,n,argv[i][0]=='c'?SEEK_CUR:SEEK_SET));
        }
    }
    printf("close %d\n",ffurl_closep(&h));
    return 0;
}
