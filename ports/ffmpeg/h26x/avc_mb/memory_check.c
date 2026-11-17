/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_mb.c"
#define xchg_mb_border checked_border
#include "avc_mb_border.h"
#undef xchg_mb_border
#include <stdio.h>

typedef struct Memory {
    uint8_t pixels[3][3 * 128];
    uint8_t borders[2][5][96];
} Memory;
static H264Context owner;
static H264SliceContext slice;
static Memory expected, actual;

static int check_borders(void)
{
    uint16_t numbers[48];
    for (unsigned j = 0; j < 48; j++)
        numbers[j] = j & 1;
    owner.slice_table = numbers + 16;
    owner.mb_width = 3; owner.mb_stride = 4;
    unsigned count = 0;
    for (unsigned f = 0; f < 512; f++)
    for (int mode = 1; mode <= 2; mode++)
    for (int x = 0; x < 3; x++)
    for (int y = 0; y < 4; y++) {
        slice.mb_x = x; slice.mb_y = y; slice.mb_xy = x + 4*y;
        slice.mb_mbaff = !!(f & 1); owner.mb_aff_frame = !!(f & 2);
        slice.mb_field_decoding_flag = !!(f & 4); slice.top_type = f & 8 ? 23 : 0;
        slice.slice_num = y & 1; slice.deblocking_filter = mode;
        owner.flags = f & 16 ? AV_CODEC_FLAG_GRAY : 0;
        for (size_t j=0; j<sizeof(expected); j++)
            ((uint8_t *)&expected)[j] = (j * 29 + f * 3 + (j >> 8)) & 255;
        actual = expected;
        for (int which = 0; which < 2; which++) {
            Memory *m = which ? &actual : &expected;
            slice.top_borders[0] = m->borders[0] + 1;
            slice.top_borders[1] = m->borders[1] + 1;
            uint8_t *planes[] = {m->pixels[0]+192,m->pixels[1]+192,m->pixels[2]+192};
            if (which)
                checked_border(&owner,&slice,planes[0],planes[1],planes[2],64,48,
                               !!(f & 32),!!(f & 64),!!(f & 128),!!(f & 256));
            else
                xchg_mb_border(&owner,&slice,planes[0],planes[1],planes[2],64,48,
                               !!(f & 32),!!(f & 64),!!(f & 128),!!(f & 256));
        }
        if (memcmp(&expected, &actual, sizeof(expected))) {
            fprintf(stderr,"border flags %u filter %d at %d,%d\n",f,mode,x,y);
            return 1;
        }
        count++;
    }
    printf("%u complete pixel and border-cache states agree\n",count);
    return 0;
}

static int check_pcm(void)
{
    uint8_t input[256 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    uint8_t dst[48], want[48];
    for (int i=0; i<256; i++)
        input[i] = i*31 + 7;
    unsigned count = 0;
    for (int depth=8; depth<=14; depth++)
    for (int start=0; start<32; start++)
    for (int width=8; width<=16; width+=8)
    for (int fill=0; fill<=1; fill++)
    for (int big=0; big<=1; big++) {
        memset(want,0xb7,sizeof(want));
        memcpy(dst,want,sizeof(want));
        GetBitContext gb;
        init_get_bits8(&gb,input,256);
        skip_bits_long(&gb,start);
        for (int i=0; i<width; i++) {
            unsigned v = fill ? 1U << (depth-1) : get_bits(&gb,depth);
            if (depth==8) want[4+i]=v;
            else if (big) AV_WB16(want+4+2*i,v);
            else AV_WL16(want+4+2*i,v);
        }
        if (!vive_avc_mb_pcm_row(input,256,dst+4,width << (depth>8),start,width,depth,fill,big) ||
            memcmp(dst,want,sizeof(dst))) {
            fprintf(stderr,"PCM depth %d start %d width %d fill %d big %d\n",depth,start,width,fill,big);
            return 1;
        }
        count++;
    }
    printf("%u bounded PCM rows match at both byte orders\n",count);
    return 0;
}

int main(void) { return check_borders() || check_pcm(); }
