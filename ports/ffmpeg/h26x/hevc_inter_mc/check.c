/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavcodec/hevc/hevcdec.h"
#define luma_mc_uni stock_luma_uni
#define luma_mc_bi stock_luma_bi
#define chroma_mc_uni stock_chroma_uni
#define chroma_mc_bi stock_chroma_bi
#include "stock_mc.h"
#undef luma_mc_uni
#undef luma_mc_bi
#undef chroma_mc_uni
#undef chroma_mc_bi
#include "hevc_inter_mc_adapter.h"

enum { WIDTH=160, HEIGHT=128, PITCH=176 };
static uint32_t seed = 94851;
static unsigned rnd(void) { seed = seed * 1664525 + 1013904223; return seed >> 8; }

static void bind_plane(AVFrame *f, int plane, uint8_t *storage, int h, int pitch)
{
    f->linesize[plane] = pitch;
    f->data[plane] = storage + (pitch < 0 ? (h-1) * -pitch : 0);
}

int main(void)
{
    static HEVCContext dec[2];
    static HEVCLocalContext local[2];
    static HEVCFrame picture[2];
    static HEVCPPS pps;
    static HEVCSPS sps;
    static AVFrame dst[2],src[2];
    static uint16_t orig[PITCH*HEIGHT], ref[2][PITCH*HEIGHT], result[2][PITCH*HEIGHT];
    static const int widths[] = {2,4,6,8,12,16,24,32,48,64}, depths[] = {8,9,10,12};
    unsigned count = 0, self = 0, clipped = 0;
    av_force_cpu_flags(0);
    for (int a=0; a<2; a++) {
        local[a].parent = &dec[a]; dec[a].cur_frame = &picture[a]; picture[a].f = &dst[a];
    }
    for (int d=0; d<4; d++) {
        int depth=depths[d], unit=1+(depth>8);
        sps.width=WIDTH; sps.height=HEIGHT; sps.pixel_shift=unit-1;
        for (int a=0; a<2; a++) {
            ff_hevc_dsp_init(&dec[a].hevcdsp, depth);
            ff_videodsp_init(&dec[a].vdsp, depth);
        }
        for (int i=0; i<PITCH*HEIGHT; i++)
            for (int a=0; a<3; a++) {
                uint8_t *p = a==2 ? (uint8_t *)orig : (uint8_t *)ref[a];
                unsigned val = rnd() & ((1u<<depth)-1);
                if (unit==1) p[i]=val; else ((uint16_t*)p)[i]=val;
            }
        for (int trial=0; trial<1200; trial++) {
            int plane=trial%3, bi=(trial/3)%2, format=1+trial/6%3;
            int hs=plane&&format!=3, vs=plane&&format==1, pw=WIDTH>>hs, ph=HEIGHT>>vs;
            int w=widths[trial/18%10], h=4*(1+rnd()%8), x=rnd()%(pw-w+1), y=rnd()%(ph-h+1);
            int target=trial%12, same=(trial/10)%4, list=rnd()&1;
            int ds=(trial&1 ? -1:1)*unit*PITCH;
            MvField field={0}; field.ref_idx[0]=1; field.ref_idx[1]=3;
            sps.hshift[1]=sps.hshift[2]=format!=3; sps.vshift[1]=sps.vshift[2]=format==1;
            int ox[]={x,0,1,pw-w,pw-1,pw, -1,3,4, x,pw+9,-8000};
            int oy[]={y,0,1,ph-h,ph-1,ph, -1,4,3, y,-13,7500};
            for (int k=0; k<2; k++) {
                int t=(target+k*5)%12, sx=2+hs,sy=2+vs;
                field.mv[k].x=(int16_t)((ox[t]-x)*(1<<sx)+(int)(rnd()% (1<<sx)));
                field.mv[k].y=(int16_t)((oy[t]-y)*(1<<sy)+(int)(rnd()% (1<<sy)));
                bind_plane(&src[k],plane,(uint8_t*)ref[k],ph, (rnd()&1 ? -1:1)*unit*PITCH);
            }
            int weight=(int)(rnd()%255)-127, offset=(int)(rnd()%256)-128;
            pps.weighted_pred_flag=trial/2%2; pps.weighted_bipred_flag=trial/4%2;
            SliceHeader *sh=&dec[0].sh;
            sh->slice_type=trial/8%3; sh->luma_log2_weight_denom=rnd()%8;
            sh->chroma_log2_weight_denom=rnd()%8;
            sh->luma_weight_l0[1]=(int)(rnd()%255)-127; sh->luma_weight_l1[3]=(int)(rnd()%255)-127;
            sh->luma_offset_l0[1]=(int)(rnd()%255)-127; sh->luma_offset_l1[3]=(int)(rnd()%255)-127;
            for (int c=0;c<2;c++) {
                sh->chroma_weight_l0[1][c]=(int)(rnd()%255)-127; sh->chroma_weight_l1[3][c]=(int)(rnd()%255)-127;
                sh->chroma_offset_l0[1][c]=(int)(rnd()%255)-127; sh->chroma_offset_l1[3][c]=(int)(rnd()%255)-127;
            }
            dec[1].sh=dec[0].sh;
            for(int a=0;a<2;a++) {
                HEVCLocalContext *lc=&local[a];
                memcpy(result[a],orig,sizeof(orig));
                memset(lc->tmp,0x5a,sizeof(lc->tmp));
                memset(lc->edge_emu_buffer,0x72,sizeof(lc->edge_emu_buffer));
                memset(lc->edge_emu_buffer2,0x31,sizeof(lc->edge_emu_buffer2));
                memset(dst[a].data,0,sizeof(dst[a].data));
                bind_plane(&dst[a],plane,(uint8_t*)result[a],ph,ds);
                uint8_t *out=dst[a].data[plane]+y*ds+x*unit;
                const AVFrame *f=same==1 ? &dst[a] : &src[0], *z=same==2 ? &dst[a] : &src[1];
                if (!plane && !bi) (a?luma_mc_uni:stock_luma_uni)(lc,&pps,&sps,out,ds,f,&field.mv[list],x,y,w,h,weight,offset);
                if (!plane && bi) (a?luma_mc_bi:stock_luma_bi)(lc,&pps,&sps,out,ds,f,&field.mv[0],x,y,w,h,z,&field.mv[1],&field);
                if (plane && !bi) (a?chroma_mc_uni:stock_chroma_uni)(lc,&pps,&sps,out,ds,f->data[plane],f->linesize[plane],list,x,y,w,h,&field,weight,offset);
                if (plane && bi) (a?ff_vive_chroma_mc_bi:stock_chroma_bi)(lc,&pps,&sps,out,ds+2*unit,f,z,x,y,w,h,&field,plane-1);
            }
            if (memcmp(result[0],result[1],sizeof(orig)) || memcmp(local[0].tmp,local[1].tmp,sizeof(local[0].tmp)) ||
                memcmp(local[0].edge_emu_buffer,local[1].edge_emu_buffer,sizeof(local[0].edge_emu_buffer)) ||
                memcmp(local[0].edge_emu_buffer2,local[1].edge_emu_buffer2,sizeof(local[0].edge_emu_buffer2))) {
                fprintf(stderr,"trial=%d depth=%d plane=%d fmt=%d bi=%d same=%d at=%d,%d block=%dx%d mv=%d,%d\n",
                        trial,depth,plane,format,bi,same,x,y,w,h,field.mv[list].x,field.mv[list].y);
                return 1;
            }
            count++; self+=same==1 || (bi && same==2); clipped+=target==10 || target==11;
        }
    }
    printf("%u stock/Surface blocks matched, including %u current-picture references and %u distant vectors\n",count,self,clipped);
    return 0;
}
