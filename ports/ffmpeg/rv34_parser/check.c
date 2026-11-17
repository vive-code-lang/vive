/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#define rv34_parse stock_rv34_parse
#define ff_rv34_parser stock_ff_rv34_parser
#include "libavcodec/rv34_parser.c"
#undef ff_rv34_parser
#undef rv34_parse
#include "rv34_parser_adapter.h"

static uint32_t seed = 76122239;
static unsigned next(void) { seed=seed*1664525+1013904223;return seed>>8; }

int main(void)
{
    AVCodecContext avctx = {0};
    uint8_t data[13+255*8+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    unsigned count=0, truncated=0;
    for (int codec=0;codec<2;codec++) {
        avctx.codec_id=codec?AV_CODEC_ID_RV40:AV_CODEC_ID_RV30;
        RV34ParseContext a={0},b={0};
        AVCodecParserContext ar={.priv_data=&a},br={.priv_data=&b};
        for (int i=0;i<16000;i++) {
            const uint8_t *ap,*bp;
            int as,bs;
            int slices=next()&255, type=(i/7)&3, stamp=next()&8191;
            if(i%31<3) stamp=(8191+i%31)&8191;
            size_t at=9+8*slices; int size=at+4;
            uint32_t hdr=next() ^ ((uint32_t)next()<<8);
            int ts=codec?29:27, ps=codec?6:7;
            hdr &= ~((UINT32_C(3)<<ts)|(UINT32_C(8191)<<ps));
            hdr |= (uint32_t)type<<ts | (uint32_t)stamp<<ps;
            data[0]=slices; AV_WB32(data+at,hdr);
            if(i%11==0) size=0;
            else if(i%11<=3) size-=i%11;
            else if(i%11==4) size+=5;
            if(size<(int)at+4) truncated++;
            int64_t pts=i%5==0?AV_NOPTS_VALUE:(int64_t)(int32_t)(next()<<8)*103;
            ar.pts=br.pts=pts;
            int ra=stock_rv34_parse(&ar,&avctx,&ap,&as,data,size);
            int rb=rv34_parse(&br,&avctx,&bp,&bs,data,size);
            if(ra!=rb || ap!=data || bp!=ap || as!=bs || as!=size ||
               a.key_dts!=b.key_dts || a.key_pts!=b.key_pts ||
               ar.pts!=br.pts || ar.pict_type!=br.pict_type) {
                fprintf(stderr,"codec=%d step=%d type=%d stamp=%d size=%d\n",codec,i,type,stamp,size);
                return 1;
            }
            count++;
        }
    }
    printf("%u consecutive stock/Surface parser calls matched (%u short packets)\n",count,truncated);
    return 0;
}
