/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/frame.h"
#include "libavcodec/vvc/data.h"
#include "libavcodec/vvc/inter.h"
#include "libavcodec/vvc/mvs.h"
#include "libavcodec/vvc/refs.h"
#include "libavutil/common.h"
#include "partition_spy.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void stock_gpm(VVCLocalContext *); void checked_gpm(VVCLocalContext *);
void stock_affine(VVCLocalContext *); void checked_affine(VVCLocalContext *);
extern const uint8_t checked_weights[6][112*112];

typedef struct Event { int kind,x,y,w,h,c; int64_t arg[5]; MvField field; } Event;
static Event events[2048], original_events[2048];
static unsigned count,lane;
static uint64_t totals[8];
static VVCLocalContext lc;
static VVCFrameContext fc;
static SliceContext sc;
static CodingUnit cu;
static VVCSPS sps;
static H266RawSPS raw;
static AVFrame dest;
static VVCFrame pictures[4];
static RefPicList rpl[2];
static MvField fields[32*32];
enum { PITCH=192, ROWS=96 };
static uint8_t image[3][PITCH*ROWS],original[sizeof(image)];

static Event *event(int kind,int x,int y,int w,int h,int c)
{
    Event *e=&events[count++];
    *e=(Event){.kind=kind,.x=x,.y=y,.w=w,.h=h,.c=c};
    if(!lane)totals[kind]++;
    return e;
}
MvField *observe_mv(const VVCFrameContext *f,int x,int y)
{
    event(0,x,y,0,0,0);
    return &fields[(y>>2)*32+(x>>2)];
}
static void intermediate(int k,int16_t *d,const VVCFrame *r,const Mv *v,int x,int y,int w,int h,int c)
{
    Event *e=event(k,x,y,w,h,c);
    e->arg[0]=d==lc.tmp;e->arg[1]=r-pictures;e->field.mv[0]=*v;
    d[0]=(int16_t)(k+x+2*y+v->x+e->arg[1]);
}
void observe_mc(VVCLocalContext *l,int16_t *d,const VVCFrame *r,const Mv *v,int x,int y,int w,int h,int c)
{ intermediate(1,d,r,v,x,y,w,h,c); }
void observe_mc_scaled(VVCLocalContext *l,int16_t *d,const VVCRefPic *r,const Mv *v,int x,int y,int w,int h,int c)
{ intermediate(2,d,r->ref,v,x,y,w,h,c); }
static void observe_blend(uint8_t *d,ptrdiff_t stride,int w,int h,const int16_t *a,const int16_t *b,
                          const uint8_t *weights,int sx,int sy)
{
    const uint8_t *bank=lane?checked_weights[0]:ff_vvc_gpm_weights[0];Event *e=event(3,0,0,w,h,0);
    e->arg[0]=(intptr_t)weights-(intptr_t)bank;e->arg[1]=(intptr_t)d-(intptr_t)image;
    e->arg[2]=stride;e->arg[3]=sx;e->arg[4]=sy;
    for(int y=0;y<h;y++)for(int x=0;x<w;x++)d[y*stride+(x<<sps.pixel_shift)]=(uint8_t)(a[0]*weights[y*sy+x*sx]+b[0]);
}
static Event *one(int k,uint8_t *d,ptrdiff_t stride,const VVCFrame *r,const MvField *m,int x,int y,int w,int h)
{
    Event *e=event(k,x,y,w,h,0);e->arg[0]=r-pictures;e->arg[1]=(intptr_t)d-(intptr_t)image;e->arg[2]=stride;e->field=*m;
    *d=(uint8_t)(k+x+w+e->arg[0]+(uint32_t)m->mv[0].x);return e;
}
void observe_mc_uni_scaled(VVCLocalContext *l,uint8_t *d,ptrdiff_t s,const VVCRefPic *r,const MvField *m,int x,int y,int w,int h,int c)
{ one(4,d,s,r->ref,m,x,y,w,h)->c=c; }
void observe_luma_prof_uni(VVCLocalContext *l,uint8_t *d,ptrdiff_t s,const VVCFrame *r,const MvField *m,int x,int y,int w,int h,int f,const int16_t *dx,const int16_t *dy)
{ Event *e=one(5,d,s,r,m,x,y,w,h);e->arg[3]=f;e->arg[4]=(int)dx[0]*17+dy[7]; }
void observe_luma_prof_bi(VVCLocalContext *l,uint8_t *d,ptrdiff_t s,const VVCRefPic *a,const VVCRefPic *b,const MvField *m,int x,int y,int w,int h)
{ one(6,d,s,a->ref,m,x,y,w,h)->arg[3]=b->ref-pictures; }
void observe_pred_regular(VVCLocalContext *l,const MvField *m,const MvField *o,int x,int y,int w,int h,int f,int c)
{ Event *e=event(7,x,y,w,h,c);e->field=*m;e->arg[0]=o!=NULL;e->arg[1]=f; }

static void setup(unsigned t,int affine)
{
    int shape=t&15,w=8<<(shape&3),h=8<<(shape>>2),fmt=(t>>10)&3,flags=1+((t>>5)%3);
    lc.fc=&fc;lc.cu=&cu;lc.sc=&sc;fc.ps.sps=&sps;sps.r=&raw;sc.rpl=rpl;fc.frame=&dest;
    raw.sps_chroma_format_idc=fmt;sps.pixel_shift=(t>>2)&1;
    for(int c=0;c<3;c++) {
        sps.hshift[c]=!!c&&(fmt==1||fmt==2);sps.vshift[c]=!!c&&fmt==1;
        int dir=t&1 ? -1 : 1;
        dest.data[c]=image[c]+(dir<0 ? (ROWS-1)*PITCH : 0);dest.linesize[c]=dir*PITCH;
    }
    cu.x0=4*((t>>6)%4);cu.y0=4*((t>>8)%4);cu.cb_width=w;cu.cb_height=h;
    cu.pu.gpm_partition_idx=(t>>4)&63;cu.pu.mi.pred_flag=flags;
    cu.pu.mi.num_sb_x=FFMIN(w/4,1<<((t>>4)%3));cu.pu.mi.num_sb_y=FFMIN(h/4,1<<((t>>6)%3));
    for(int k=0;k<2;k++) {
        for(int j=0;j<2;j++) {
            rpl[k].refs[j].ref=&pictures[2*k+j];rpl[k].refs[j].is_scaled=(t>>(k+2*j))&1;
        }
        MvField *m=&cu.pu.gpm_mv[k];
        m->pred_flag=1+((t>>(k+3))&1);m->ref_idx[0]=(t>>k)&1;m->ref_idx[1]=(t>>(k+1))&1;
        m->mv[0]=(Mv){(int)t+3*k,-47*k};m->mv[1]=(Mv){-((int)t+7*k),193*k};
        cu.pu.cb_prof_flag[k]=(t>>k)&1;cu.pu.diff_mv_x[k][0]=(int16_t)(t+k);cu.pu.diff_mv_y[k][7]=(int16_t)(17*k-t);
    }
    if(t>=4096)rpl[t&1].refs[(t>>1)&1].ref=NULL;
    if(affine) {
        for(unsigned i=0;i<32*32;i++) {
            MvField *m=&fields[i];memset(m,0,sizeof(*m));m->pred_flag=flags;
            m->ref_idx[0]=(i+t)&1;m->ref_idx[1]=(i/3+t)&1;
            m->bcw_idx=(t+i)%5;m->hpel_if_idx=(i>>1)&1;m->ciip_flag=(i>>2)&1;
            for(unsigned k=0;k<2;k++) {
                m->mv[k].x=(int32_t)(0x7ffffffdu+13*i+41*k+t);
                m->mv[k].y=(i&3)?(int32_t)(t*11-22*i+3*k):INT32_MIN;
            }
        }
    }
    fc.vvcdsp.inter.put_gpm=observe_blend;
}

static void compare(unsigned t,int affine)
{
    setup(t,affine);unsigned original_count=0;int16_t saved0=0,saved1=0;
    for(lane=0;lane<2;lane++) {
        count=0;lc.tmp[0]=29;lc.tmp1[0]=31;memset(image,0x61,sizeof(image));
        if(affine) { if(lane)checked_affine(&lc);else stock_affine(&lc); }
        else { if(lane)checked_gpm(&lc);else stock_gpm(&lc); }
        if(!lane) {
            original_count=count;memcpy(original_events,events,count*sizeof(*events));
            memcpy(original,image,sizeof(image));saved0=lc.tmp[0];saved1=lc.tmp1[0];
        } else if(original_count!=count||memcmp(original_events,events,count*sizeof(*events))||
                  memcmp(original,image,sizeof(image))||saved0!=lc.tmp[0]||saved1!=lc.tmp1[0]) {
            fprintf(stderr,"%s case %u: events %u/%u, format %d, %dx%d\n",affine?"affine":"GPM",t,
                    original_count,count,raw.sps_chroma_format_idc,cu.cb_width,cu.cb_height);exit(1);
        }
    }
}
int main(void)
{
    if(memcmp(checked_weights,ff_vvc_gpm_weights,sizeof(checked_weights)))return 2;
    for(unsigned t=0;t<4608;t++) {compare(t,0);compare(t,1);}
    printf("75264 immutable weights, 4608 GPM and 4608 affine CUs matched; MC %llu/%llu, blends %llu, scaled/uni/bi %llu/%llu/%llu, chroma %llu\n",
           (unsigned long long)totals[1],(unsigned long long)totals[2],(unsigned long long)totals[3],
           (unsigned long long)totals[4],(unsigned long long)totals[5],(unsigned long long)totals[6],
           (unsigned long long)totals[7]);return 0;
}
