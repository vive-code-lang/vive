/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/url.h"
int main(int argc,char **argv)
{
    char normalized[64];URLContext *h=NULL;uint8_t data[4]={0};
    ff_make_absolute_url(normalized,sizeof(normalized),"http://host/a/b","../z");
    int open=ffurl_open_whitelist(&h,argv[1],AVIO_FLAG_READ,NULL,NULL,"file",NULL,NULL);
    if (open<0)return 2;
    int64_t size=ffurl_size(h);int read=ffurl_read_complete(h,data,sizeof(data));
    int closed=ffurl_closep(&h);
    printf("%d %s %"PRId64" %d %c%c%c%c %d\n",!!avio_protocol_get_class("file"),
           normalized,size,read,data[0],data[1],data[2],data[3],closed);
    return 0;
}
