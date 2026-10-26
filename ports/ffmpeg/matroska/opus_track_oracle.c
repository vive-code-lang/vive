/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only. ffprobe does not print AVCodecParameters.seek_preroll. */
#include <stdio.h>
#include <libavformat/avformat.h>

static void timing(const AVCodecParameters *p)
{
    printf("%d %d %d\n",p->sample_rate,p->initial_padding,p->seek_preroll);
}

int main(int argc,char **argv)
{
    AVFormatContext *input=NULL;
    if (argc!=2 || avformat_open_input(&input,argv[1],NULL,NULL)<0) return 1;
    int rc=1;
    if (input->nb_streams==1 && input->streams[0]->codecpar->codec_id==AV_CODEC_ID_OPUS) {
        timing(input->streams[0]->codecpar);
        if (avformat_find_stream_info(input,NULL)>=0) { timing(input->streams[0]->codecpar); rc=0; }
    }
    avformat_close_input(&input);
    return rc;
}
