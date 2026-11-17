/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
int main(int argc,char **argv)
{
    URLContext *s=NULL;AVDictionary *opts=NULL;
    av_log_set_level(getenv("VIVE_PROTOCOL_TEST_LOG") ? AV_LOG_DEBUG : AV_LOG_QUIET);
    av_dict_set(&opts,"rtmp_app","custom",0);
    av_dict_set(&opts,"rtmp_playpath","track",0);
    av_dict_set(&opts,"rtmp_flashver","ViveFixture",0);
    av_dict_set(&opts,"rtmp_pageurl","http://fixture.invalid/page",0);
    av_dict_set(&opts,"rtmp_swfurl","http://fixture.invalid/swf",0);
    av_dict_set(&opts,"rtmp_conn","S:alpha  B:1 N:12",0);
    av_dict_set(&opts,"rtmp_buffer","678",0);
    av_dict_set(&opts,"rtmp_subscribe","track",0);
    int ret=ffurl_open_whitelist(&s,argv[1],AVIO_FLAG_READ,NULL,&opts,NULL,NULL,NULL);
    av_dict_free(&opts);printf("open %d\n",ret);
    if(ret<0)return 0;
    printf("stream %d fd %d\n",s->is_streamed,ffurl_get_file_handle(s)>=0);
    printf("pause %d\n",s->prot->url_read_pause(s,1));
    printf("resume %d\n",s->prot->url_read_pause(s,0));
    int test[][3]={{-1,1001,0},{-1,1001,AVSEEK_FLAG_BACKWARD},{-1,-1001,0},{0,314,0},{0,2,AVSEEK_FLAG_BYTE}};
    for(size_t i=0;i<sizeof(test)/sizeof(test[0]);i++){
        int *v=test[i];printf("seek %"PRId64"\n",s->prot->url_read_seek(s,v[0],v[1],v[2]));
    }
    printf("close %d\n",ffurl_closep(&s));return 0;
}
