/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile the pinned stock translation unit too, to compare its private CABAC
 * register state, adapted probabilities, Rice statistics and reconstruction. */
#include <stdint.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/hevc/cabac.c"
#include "hevc_residual_adapter.h"

static uint32_t seed = 15443;
static unsigned rnd(void) { seed = 1664525*seed + 1013904223; return seed >> 13; }

static uint8_t diagnostics[2][1024];
static unsigned seen[2], phase;
static void capture(void *context, int level, const char *format, va_list args)
{
    if (!strcmp(format,"CABAC_MAX_BIN : %d\n"))
        diagnostics[phase][seen[phase]++]=va_arg(args,int);
}

int main(void)
{
    static HEVCContext s[2];
    static HEVCLocalContext loc[2];
    static HEVCFrame pic[2];
    static AVFrame frames[2];
    static HEVCPPS pps;
    static HEVCSPS sps;
    static uint16_t pixels[2][40*36], original[40*36];
    _Alignas(32) static uint8_t input[8192 + AV_INPUT_BUFFER_PADDING_SIZE];
    const unsigned depths[] = {8,9,10,12};
    unsigned cases=0, logs=0;
    pps.sps=&sps;
    av_log_set_level(AV_LOG_ERROR);
    av_log_set_callback(capture);
    for (int a=0;a<2;a++) {
        loc[a].parent=&s[a]; s[a].cur_frame=&pic[a]; pic[a].f=&frames[a];
    }
    for (int d=0;d<4;d++) {
        int depth=depths[d], unit=1+(depth>8), mask=(1<<depth)-1;
        sps.bit_depth=depth; sps.pixel_shift=depth>8; sps.qp_bd_offset=6*(depth-8);
        ff_hevc_dsp_init(&s[0].hevcdsp,depth);
        s[1].hevcdsp=s[0].hevcdsp;
        for (int trial=0;trial<480;trial++) {
            const int log_n=2+rnd()%4, n=1<<log_n, chroma=rnd()%3, scan=log_n>3 ? SCAN_DIAG : rnd()%3;
            const int dir=trial&1 ? -1 : 1;
            const int odd=rnd()&1;
            for (unsigned k=0;k<sizeof(input);k++) input[k]=rnd();
            if (trial%17==0) memset(input,255,sizeof(input));
            if (trial%19==0) memset(input,0,sizeof(input));
            input[odd]&=127;
            if (ff_init_cabac_decoder(&loc[0].cc,input+odd,8192-odd)<0) return 2;
            loc[1].cc=loc[0].cc;
            for (unsigned i=0;i<sizeof(loc[0].cabac_state);i++)
                loc[0].cabac_state[i]=loc[1].cabac_state[i]=trial%5 ? rnd()%126 : (rnd()%16);
            for (unsigned i=0;i<sizeof(loc[0].stat_coeff);i++)
                loc[0].stat_coeff[i]=loc[1].stat_coeff[i]=rnd()%16;
            sps.chroma_format_idc=1+rnd()%3;
            sps.explicit_rdpcm_enabled=rnd()&1;
            sps.implicit_rdpcm_enabled=rnd()&1;
            sps.transform_skip_context_enabled=rnd()&1;
            sps.transform_skip_rotation_enabled=rnd()&1;
            sps.persistent_rice_adaptation_enabled=rnd()&1;
            sps.scaling_list_enabled=rnd()&1;
            pps.scaling_list_data_present_flag=rnd()&1;
            pps.transform_skip_enabled_flag=rnd()&1; pps.log2_max_transform_skip_block_size=2+rnd()%4;
            pps.sign_data_hiding_flag=rnd()&1;
            for (unsigned i=0;i<sizeof(pps.scaling_list);i++) {
                ((uint8_t *)&sps.scaling_list)[i]=rnd();
                ((uint8_t *)&pps.scaling_list)[i]=rnd();
            }
            const int bypass=rnd()&1, intra=rnd()&1, mode=rnd()%3 ? rnd()%35 : (rnd()&1 ? 10 : 26);
            const int qp=(int)(rnd()%(52+sps.qp_bd_offset))-sps.qp_bd_offset;
            const int offset=(int)(rnd()%25)-12;
            const int cross=chroma ? (rnd()&1) : trial%53==0, scale=(int)(rnd()%15)-7;
            const int x0=trial%7, y0=trial%4;
            sps.hshift[chroma]=chroma && sps.chroma_format_idc!=3;
            sps.vshift[chroma]=chroma && sps.chroma_format_idc==1;
            pps.cb_qp_offset=(trial%9)-4; pps.cr_qp_offset=3-(trial%7);
            for (int i=0;i<40*36;i++) {
                if (unit==1) ((uint8_t*)original)[i]=rnd();
                else original[i]=rnd()&mask;
            }
            for (int i=0;i<n*n*2;i++) {
                loc[0].edge_emu_buffer[i]=loc[1].edge_emu_buffer[i]=rnd();
                loc[0].edge_emu_buffer2[i]=loc[1].edge_emu_buffer2[i]=rnd();
            }
            for (int a=0;a<2;a++) {
                loc[a].cu.cu_transquant_bypass_flag=bypass;
                loc[a].cu.pred_mode=intra ? MODE_INTRA : MODE_INTER;
                loc[a].tu.intra_pred_mode=mode;
                loc[a].tu.intra_pred_mode_c=(mode+10)%35;
                loc[a].qp_y=qp; loc[a].tu.cu_qp_offset_cb=offset; loc[a].tu.cu_qp_offset_cr=-offset;
                s[a].sh.slice_cb_qp_offset=(trial%5)-2; s[a].sh.slice_cr_qp_offset=2-(trial%4);
                loc[a].tu.cross_pf=cross; loc[a].tu.res_scale_val=scale;
                memcpy(pixels[a],original,sizeof(original));
                frames[a].data[chroma]=(uint8_t*)pixels[a]+(dir<0?35*40*unit:0);
                frames[a].linesize[chroma]=dir*40*unit;
            }
            seen[0]=seen[1]=phase=0;
            ff_hevc_hls_residual_coding(&loc[0],&pps,x0,y0,log_n,scan,chroma);
            phase=1;
            checked_hevc_residual(&loc[1],&pps,x0,y0,log_n,scan,chroma);
            const HEVCLocalContext *a=&loc[0],*b=&loc[1];
            int state=a->cc.low!=b->cc.low || a->cc.range!=b->cc.range ||
                      a->cc.bytestream!=b->cc.bytestream ||
                      memcmp(a->cabac_state,b->cabac_state,sizeof(a->cabac_state));
            int stat=memcmp(a->stat_coeff,b->stat_coeff,sizeof(a->stat_coeff));
            int coeff=memcmp(chroma?a->edge_emu_buffer2:a->edge_emu_buffer,
                             chroma?b->edge_emu_buffer2:b->edge_emu_buffer,n*n*2);
            int pixel=memcmp(pixels[0],pixels[1],sizeof(original));
            int errors=seen[0]!=seen[1] || memcmp(diagnostics[0],diagnostics[1],seen[0]);
            logs += seen[0];
            if (state || stat || coeff || pixel || errors) {
                fprintf(stderr,"depth=%d trial=%d log=%d c=%d scan=%d state=%d stat=%d coeff=%d pixels=%d\n",
                        depth,trial,log_n,chroma,scan,state,stat,coeff,pixel);
                return 1;
            }
            cases++;
        }
    }
    printf("%u stock/Surface HEVC residual histories and %u Rice diagnostics matched\n",cases,logs);
    return 0;
}
