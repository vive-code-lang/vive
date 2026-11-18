/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/aac/aacdec.h"
#include "libavcodec/aac/aacdec_ac.h"
#include "libavcodec/aac/aacdec_lpd.h"
#include "libavcodec/aactab.h"
#include "libavutil/intreadwrite.h"

static uint32_t random_state = 0x4e8a0731;
static uint32_t random_word(void)
{
    random_state = random_state * 1664525 + 1013904223;
    return random_state;
}
static void record(uint32_t value)
{
    uint8_t data[4]; AV_WL32(data,value); fwrite(data,1,sizeof(data),stdout);
}

static int arithmetic(void)
{
    static const int sizes[] = {96,128,768,1024};
    for (int a=0;a<4;a++) for (int b=0;b<4;b++) for (int reset=0;reset<2;reset++) {
        AACArithState state = { .last_len=sizes[a] };
        for (int i=0;i<sizeof(state.last);i++) state.last[i]=random_word()&15;
        record(ff_aac_ac_map_process(&state,reset,sizes[b]));
        for (int i=0;i<sizes[b]/2;i++) {
            record(ff_aac_ac_get_context(&state,0,i,sizes[b]));
            uint16_t a = random_word(), b = random_word();
            ff_aac_ac_update_context(&state, i, a, b);
        }
        ff_aac_ac_finish(&state,sizes[b]/4,sizes[b]);
        fwrite(&state,1,sizeof(state),stdout);
    }
    for (unsigned i=0;i<FF_ARRAY_ELEMS(ff_aac_ac_hash_m);i++) {
        uint32_t key=ff_aac_ac_hash_m[i]>>8;
        for (int d=-1;d<=1;d++) record(ff_aac_ac_get_pk(key+d));
    }
    for (int row=0;row<256;row++) {
        uint8_t data[128+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
        for (int i=0;i<128;i++) data[i]=random_word()>>24;
        for (int k=0;k<4;k++) {
            uint16_t cdf[27]; const unsigned widths[]={2,4,17,27}; unsigned n=widths[k];
            for (unsigned i=0;i<n;i++) cdf[i]=(16384*(n-1-i))/n;
            GetBitContext gb; AACArith ac; init_get_bits8(&gb,data,128);
            skip_bits_long(&gb,row%8); ff_aac_ac_init(&ac,&gb);
            for (int i=0;i<64;i++) {
                record(ff_aac_ac_decode(&ac,&gb,cdf,n));record(ac.low);record(ac.high);
                record(ac.val);record(get_bits_count(&gb));
            }
        }
    }
    return 0;
}

static void lpd(void)
{
    for (int i=0;i<640;i++) {
        AACUsacElemData e; memset(&e,0x35,sizeof(e));
        AACUSACConfig config = { .core_frame_len = (i&1)?768:1024 };
        uint8_t data[128+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        for (int j=0;j<128;j++) data[j]=random_word()>>24;
        if (!(i%11)) memset(data,0xff,128);
        if (!(i%13)) memset(data,0,128);
        GetBitContext gb; init_get_bits8(&gb,data,128); skip_bits_long(&gb,i%8);
        if (i&2) record(ff_aac_parse_fac_data(&e,&gb,i&1,8*(i%11)));
        else record(ff_aac_ldp_parse_channel_stream(NULL,&config,&e,&gb));
        record(get_bits_count(&gb)); fwrite(&e.ldp,1,sizeof(e.ldp),stdout);fwrite(&e.fac,1,sizeof(e.fac),stdout);
    }
}
int main(void) { arithmetic(); lpd(); return ferror(stdout)!=0; }
