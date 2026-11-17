/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavcodec/rv34.h"
#include "libavcodec/rv34data.h"
#include "libavcodec/rv34vlc.h"

static RV34VLC intra_vlcs[NUM_INTRA_TABLES], inter_vlcs[NUM_INTER_TABLES];
static VLCElem table_data[117592];

#define rv34_gen_vlc_ext original_gen_ext
#define rv34_gen_vlc original_gen
#define rv34_init_tables original_tables
#define rv34_decode_cbp original_cbp
#define rv34_decode_block original_block
#define choose_vlc_set original_set
#include "stock_entropy.h"
#undef rv34_gen_vlc_ext
#undef rv34_gen_vlc
#undef rv34_init_tables
#undef rv34_decode_cbp
#undef rv34_decode_block
#undef choose_vlc_set
#define CONFIG_LIBVIVE_RV34_ENTROPY 1
#include "rv34_entropy_adapter.h"
#include "checked_tables.h"

static uint32_t random_word(void)
{
    static uint32_t v=0x73679321;
    v^=v<<13; v^=v>>17; v^=v<<5;
    return v;
}
static int same_reader(GetBitContext *a, GetBitContext *b)
{
    uint8_t s[24]={0}, t[24]={0};
    vive_ff_load_bits(s,a); vive_ff_load_bits(t,b);
    return !memcmp(s,t,sizeof(s));
}

int main(void)
{
    static VLCElem native[FF_ARRAY_ELEMS(table_data)];
    static RV34VLC original_intra[NUM_INTRA_TABLES], original_inter[NUM_INTER_TABLES];
    original_tables();
    memcpy(native,table_data,sizeof(native));
    memcpy(original_intra,intra_vlcs,sizeof(intra_vlcs)); memcpy(original_inter,inter_vlcs,sizeof(inter_vlcs));
    memset(table_data,0,sizeof(table_data)); memset(intra_vlcs,0,sizeof(intra_vlcs)); memset(inter_vlcs,0,sizeof(inter_vlcs));
    rv34_init_tables();
    if (memcmp(native,table_data,sizeof(native)) || memcmp(original_intra,intra_vlcs,sizeof(intra_vlcs)) ||
        memcmp(original_inter,inter_vlcs,sizeof(inter_vlcs))) {
        fputs("canonical VLC table or descriptor changed\n",stderr);
        return 1;
    }
    uint8_t data[64+AV_INPUT_BUFFER_PADDING_SIZE];
    unsigned dconly=0, chroma=0, nz=0;
    for (int i=0; i<8192; ++i) {
        unsigned mode=i&1, q=(i>>1)&31, mod=(i>>6)&3;
        const RV34VLC *v=choose_vlc_set(q,mod,mode);
        if (v!=original_set(q,mod,mode)) return 1;
        int n=(i%8==0)?(int)(random_word()%20):96+(int)(random_word()%300), start=random_word()%8;
        for (size_t j=0;j<sizeof(data);j++) {
            uint8_t sample=random_word();
            data[j]=i%7==0?0:i%7==1?255:sample;
        }
        GetBitContext a,b;
        init_get_bits(&a,data,n);skip_bits_long(&a,start);b=a;
        int table=mode?0:(i>>3)&1;
        int ref=original_cbp(&a,v,table), got=rv34_decode_cbp(&b,v,table);
        if(ref!=got || !same_reader(&a,&b)) {
            fprintf(stderr,"CBP case %d reader %d/%d result %x/%x at %d/%d\n",i,
                    CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,ref,got,get_bits_count(&a),get_bits_count(&b));
            return 1;
        }
        chroma+=!!(ref&0xff0000);
        int16_t old[16], result[16], before[16];
        for (int j=0;j<16;j++) old[j]=result[j]=before[j]=random_word();
        int fc=(i>>5)%(mode?2:4), sc=(i>>4)&1;
        int q0=rv34_qscale_tab[random_word()%32],q1=rv34_qscale_tab[random_word()%32],q2=rv34_qscale_tab[random_word()%32];
        ref=original_block(old,&a,v,fc,sc,q0,q1,q2);got=rv34_decode_block(result,&b,v,fc,sc,q0,q1,q2);
        if(ref!=got || memcmp(old,result,sizeof(old)) || !same_reader(&a,&b)) {
            fprintf(stderr,"coeff case %d reader %d/%d flags %d/%d at %d/%d\n",i,
                    CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,ref,got,get_bits_count(&a),get_bits_count(&b));
            return 1;
        }
        dconly+=!ref;
        for(int j=0;j<16;j++) nz+=old[j]!=before[j];
    }
    printf("reader %d/%d: 117592 table cells, 8192 coded patterns and 8192 blocks matched (%u DC only, %u chroma patterns, %u coefficient writes)\n",
           CACHED_BITSTREAM_READER,UNCHECKED_BITSTREAM_READER,dconly,chroma,nz);
    return 0;
}
