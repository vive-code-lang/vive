/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/aac/aacdec_usac.c"
static uint32_t rnd=0x1512abcd;
static unsigned random_byte(void) { rnd=rnd*1664525+1013904223;return rnd>>24; }
int main(void) {
    AACDecContext *ac=av_mallocz(sizeof(*ac)); ac->avctx=avcodec_alloc_context3(NULL);
    av_log_set_level(AV_LOG_QUIET); 
    for (int n=0;n<512;n++) {
        AACUsacMPSData *m=av_mallocz(sizeof(*m));AACUsacElemConfig ec={0};AACUSACConfig u={0};
        uint8_t src[2048+AV_INPUT_BUFFER_PADDING_SIZE]={0};
        for (int i=0;i<2048;i++) src[i]=n<64?0:n<128?0xff:random_byte();
        ec.mps.freq_res=1+n%7;ec.mps.high_rate_mode=n&1;ec.mps.phase_coding=n>>1&1;
        ec.mps.otts_bands_phase=2;ec.mps.temp_shape_config=n>>2&3;u.core_sbr_frame_len_idx=n>>3&7;
        GetBitContext gb;init_get_bits8(&gb,src,2048);skip_bits_long(&gb,n%8);
        int ret=parse_mps212(ac,&u,m,&ec,&gb,n>>1&1);int pos=get_bits_count(&gb);
        fwrite(&ret,1,sizeof(ret),stdout);fwrite(&pos,1,sizeof(pos),stdout);fwrite(m,1,sizeof(*m),stdout);av_free(m);
    }
    avcodec_free_context(&ac->avctx);av_free(ac);return ferror(stdout)!=0;
}
