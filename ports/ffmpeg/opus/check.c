/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only differential against FFmpeg's registered Opus packet parser. */
#include "packet.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavutil/intreadwrite.h>
#include <libavutil/log.h>

int main(void)
{
    const uint64_t sentinel=UINT64_C(0xfedcba9876543210);
    AVCodecParserContext *parser=av_parser_init(AV_CODEC_ID_OPUS);
    AVCodecContext *ctx=avcodec_alloc_context3(NULL);
    if (!parser || !ctx) return 1;
    parser->flags|=PARSER_FLAG_COMPLETE_FRAMES;
    av_log_set_level(AV_LOG_QUIET);
    uint8_t header[9];
    int rc=1;
    for (;;) {
        size_t got=fread(header,1,sizeof(header),stdin);
        if (!got && feof(stdin)) { rc=0; break; }
        if (got!=sizeof(header)) break;
        uint32_t size=AV_RL32(header+1), declared=AV_RL32(header+5);
        uint8_t *p=calloc(1,(size_t)size+AV_INPUT_BUFFER_PADDING_SIZE+1);
        if (!p || fread(p+1,1,size,stdin)!=size) { free(p); break; }
        uint64_t out[4]={sentinel,sentinel,sentinel,sentinel};
        bool ok;
        int stock=0;
        if (header[0]=='H') {
            ok=vive_opus_head(p,size+1,1,declared,out,out+1,out+2,out+3);
        } else if (header[0]=='T') {
            ok=vive_opus_toc(p,size+1,1,declared,out);
        } else {
            ok=vive_opus_packet(p,size+1,1,declared,out);
            if (declared==size && size) {
                uint8_t *packet=NULL;
                int n=0;
                av_parser_parse2(parser,ctx,&packet,&n,p+1,(int)size,AV_NOPTS_VALUE,AV_NOPTS_VALUE,0);
                if (n) stock=parser->duration;
            }
        }
        free(p);
        if (!ok && (out[0]!=sentinel || out[1]!=sentinel || out[2]!=sentinel || out[3]!=sentinel)) break;
        printf("%d %d",ok,stock);
        unsigned count=header[0]=='H' ? 4 : 1;
        for (unsigned i=0;ok && i<count;i++) printf(" %" PRIu64,out[i]);
        putchar('\n');
    }
    av_parser_close(parser);
    avcodec_free_context(&ctx);
    return rc;
}
