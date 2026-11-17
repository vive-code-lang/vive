/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libbluray/bluray.h>
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/opt.h"

static URLContext *open_url(const char *disc,int list,int chapter,int angle,int *status)
{
    char uri[1024];URLContext *h=NULL;AVDictionary *opts=NULL;
    snprintf(uri,sizeof(uri),"bluray:%s",disc);
    av_dict_set_int(&opts,"playlist",list,0);av_dict_set_int(&opts,"chapter",chapter,0);av_dict_set_int(&opts,"angle",angle,0);
    *status=ffurl_open_whitelist(&h,uri,AVIO_FLAG_READ,NULL,&opts,NULL,NULL,NULL);
    av_dict_free(&opts);return h;
}

static int raw(const char *disc,int list,int titles)
{
    BLURAY *b=bd_open(disc,NULL);
    if (!b)return 2;
    unsigned count=bd_get_titles(b,TITLES_RELEVANT,180);
    if (titles) {
        for (unsigned i=0;i<count;i++) {
            BLURAY_TITLE_INFO *t=bd_get_title_info(b,i,0);
            if (t) {printf("%u %"PRIu64" %u\n",t->playlist,t->duration,t->chapter_count);bd_free_title_info(t);}
        }
    } else {
        if (!bd_select_playlist(b,list))return 3;
        uint8_t buf[32768];int n;
        while ((n=bd_read(b,buf,sizeof(buf)))>0)
            if (fwrite(buf,1,n,stdout)!=(size_t)n)return 4;
        if (n<0)return 5;
    }
    bd_close(b);return 0;
}

static int relative(URLContext *h,const char *disc,int list)
{
    BLURAY *b=bd_open(disc,NULL);
    if (!b || !bd_get_titles(b,TITLES_RELEVANT,180) || !bd_select_playlist(b,list))return 2;
    uint8_t data[300],expect[300];
    int n=ffurl_read_complete(h,data,sizeof(data)),m=bd_read(b,expect,sizeof(expect));
    if (n!=m || n<0 || memcmp(data,expect,n))return 3;
    int64_t actual=ffurl_seek(h,6144,SEEK_CUR),wanted=bd_seek(b,bd_tell(b)+6144);
    printf("relative %"PRId64" %"PRId64"\n",actual,wanted);
    if (actual!=wanted)return 4;
    actual=ffurl_seek(h,-6144,SEEK_END);wanted=bd_seek(b,bd_get_title_size(b)-6144);
    printf("from_end %"PRId64" %"PRId64"\n",actual,wanted);
    if (actual!=wanted)return 5;
    n=ffurl_read_complete(h,data,sizeof(data));m=bd_read(b,expect,sizeof(expect));
    if (n!=m || n<0 || memcmp(data,expect,n))return 6;
    printf("before_start %"PRId64"\n",ffurl_seek(h,-1,SEEK_SET));
    bd_close(b);return 0;
}

int main(int argc,char **argv)
{
    if (argc<3)return 2;
    av_log_set_level(AV_LOG_QUIET);
    if (!strcmp(argv[1],"titles"))return raw(argv[2],0,1);
    int list=atoi(argv[3]),rc;
    if (!strcmp(argv[1],"raw"))return raw(argv[2],list,0);
    URLContext *h=open_url(argv[2],list,argc>4?atoi(argv[4]):1,argc>5?atoi(argv[5]):0,&rc);
    printf("open %d\n",rc);
    if (!h)return 0;
    if (!strcmp(argv[1],"relative"))rc=relative(h,argv[2],list);
    else {
        int64_t playlist=-1,size=ffurl_seek(h,0,AVSEEK_SIZE);
        av_opt_get_int(h->priv_data,"playlist",0,&playlist);
        printf("playlist %"PRId64" size %"PRId64"\n",playlist,size);
        uint8_t data[24];
        int n=ffurl_read(h,data,sizeof(data));
        printf("read %d ",n);
        for (int i=0;i<n;i++)printf("%02x",data[i]);
        printf("\nseek %"PRId64"\n",ffurl_seek(h,38400,SEEK_SET));
        printf("unsupported %"PRId64"\n",h->prot->url_seek(h,0,77));
    }
    printf("close %d\n",ffurl_closep(&h));
    return rc;
}
