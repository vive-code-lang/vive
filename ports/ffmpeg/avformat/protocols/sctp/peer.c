/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/url.h"
#include "libavutil/error.h"
#include "libavutil/log.h"

static int descriptors(void)
{
    DIR *d = opendir("/proc/self/fd");
    int n = 0;
    while (readdir(d)) n++;
    closedir(d);
    return n;
}

int main(int argc, char **argv)
{
    const char *action = argv[1];
    URLContext *h = NULL;
    int status, tagged = atoi(argv[3]), server = !strcmp(action,"server");
    setvbuf(stdout,NULL,_IOLBF,0);
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(action,"leaks")) {
        int before = descriptors();
        for (int i=0;i<4;i++) {
            status=ffurl_open_whitelist(&h,argv[2],AVIO_FLAG_READ_WRITE,NULL,NULL,NULL,NULL,NULL);
            if (status>=0) return 2;
        }
        printf("leaked %d\n",descriptors()-before);
        return 0;
    }
    status=ffurl_open_whitelist(&h,argv[2],AVIO_FLAG_READ_WRITE,NULL,NULL,NULL,NULL,NULL);
    printf("open %d\n",status);
    if (status<0) return 0;
    uint8_t data[32], packet[]={0,3,'p','i','n','g'};
    if (!strcmp(action,"short")) {
        data[0]=0xc7; data[1]=0xd8;
        h->flags |= AVIO_FLAG_NONBLOCK;
        int error=h->prot->url_read(h,data,1);
        printf("short %d canary %02x%02x\n",error,data[0],data[1]);
    } else {
        if (!server) {
            int original=h->flags;
            h->flags |= AVIO_FLAG_NONBLOCK;
            int empty=h->prot->url_read(h,data,sizeof(data));
            h->flags=original;
            printf("empty %d\n",empty);
            int bad=tagged ? h->prot->url_write(h,packet,1) : 0;
            uint8_t overflow[]={0,99,'x'};
            int invalid=tagged ? h->prot->url_write(h,overflow,sizeof(overflow)) : 0;
            int wrote=h->prot->url_write(h,packet+(tagged?0:2),tagged?6:4);
            printf("write %d small %d invalid %d\n",wrote,bad,invalid);
        }
        int n=ffurl_read(h,data,sizeof(data));
        printf("read %d ",n);
        for (int i=0;i<n;i++) printf("%02x",data[i]);
        puts("");
        if (server) printf("write %d\n", h->prot->url_write(h,packet+(tagged?0:2),tagged?6:4));
    }
    printf("close %d\n",ffurl_closep(&h));
    return 0;
}
