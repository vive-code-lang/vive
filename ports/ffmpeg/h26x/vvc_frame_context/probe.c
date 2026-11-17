/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
static VVCContext decoder;
static VVCFrameContext ring[3];
static AVCodecContext av;
static VVCSPS sps;
static int refusal,acquires,failed_service;
static int refused(void){return acquires++==refusal;}
AVFrame *probe_av_frame_alloc(void){return refused()?NULL:av_frame_alloc();}
AVRefStructPool *probe_av_refstruct_pool_alloc(size_t size,unsigned flags)
{ return refused()?NULL:av_refstruct_pool_alloc(size,flags); }
int probe_av_frame_ref(AVFrame *dst,const AVFrame *src)
{ return refused()?AVERROR(ENOMEM):av_frame_ref(dst,src); }
int probe_pic_arrays_init(VVCContext *s,VVCFrameContext *fc)
{ printf(" tables%td",fc-ring);return failed_service==1?-201:0; }
void probe_ff_vvc_dsp_init(VVCDSPContext *ctx,int bits){printf(" dsp%d",bits);}
void probe_ff_videodsp_init(VideoDSPContext *ctx,int bits){printf(" video%d",bits);}
int probe_ff_vvc_sei_replace(VVCSEI *dst,const VVCSEI *src)
{ printf(" sei-copy");return failed_service==2?-202:ff_vvc_sei_replace(dst,src); }
static void snapshot(const VVCFrameContext *f)
{
    printf(" o%d pools%d/%d",f->output_frame!=NULL,f->cu_pool!=NULL,f->tu_pool!=NULL);
    for(unsigned i=0;i<FF_ARRAY_ELEMS(f->DPB);i++) {
        const VVCFrame *p=&f->DPB[i];
        printf(" %d%d",p->frame!=NULL,p->frame_grain!=NULL);
        if (p->frame&&p->frame->buf[0]) {
            printf("(%u/%d g%d",p->frame->data[0][0],av_buffer_get_ref_count(p->frame->buf[0]),p->needs_fg);
            if(p->frame_grain->buf[0])printf(":%u/%d",p->frame_grain->data[0][0],av_buffer_get_ref_count(p->frame_grain->buf[0]));
            printf(" refs%x fields%d/%d/%d/%d/%d/%d/%d)",(p->sps!=NULL)|((p->pps!=NULL)<<1)|
                   ((p->progress!=NULL)<<2)|((p->rpl!=NULL)<<3)|((p->rpl_tab!=NULL)<<4)|
                   ((p->tab_dmvr_mvf!=NULL)<<5)|((p->hwaccel_picture_private!=NULL)<<6),
                   p->nb_rpl_elems,p->poc,p->ctb_count,p->ref_width,p->ref_height,p->flags,p->sequence);
        }
    }
    printf(" sei%d/%d",f->sei.picture_hash.present,f->sei.frame_field_info.present);
}
static void setup_frame(VVCFrame *p,int n,int grain)
{
    p->frame->format=AV_PIX_FMT_GRAY8;p->frame->width=4;p->frame->height=3;
    if(av_frame_get_buffer(p->frame,0)<0)abort();
    p->frame->data[0][0]=41+n;p->needs_fg=grain;
    if(grain) {
        p->frame_grain->format=AV_PIX_FMT_GRAY8;p->frame_grain->width=4;p->frame_grain->height=3;
        if(av_frame_get_buffer(p->frame_grain,0)<0)abort();
        p->frame_grain->data[0][0]=90+n;
    }
    p->sps=av_refstruct_allocz(1);p->pps=av_refstruct_allocz(1);p->progress=av_refstruct_allocz(1);
    p->rpl_tab=av_refstruct_allocz(1);p->rpl=av_refstruct_allocz(1);p->tab_dmvr_mvf=av_refstruct_allocz(1);
    p->hwaccel_picture_private=av_refstruct_allocz(1);p->nb_rpl_elems=n+2;p->poc=n*37;
    p->ctb_count=n+5;p->ref_width=n+7;p->ref_height=n+11;p->flags=VVC_FRAME_FLAG_SHORT_REF;p->sequence=13+n;
}
int main(void)
{
    const int count=FF_ARRAY_ELEMS(ring[0].DPB);
    for(int err=0;err<=2*count+4;err++) {
        memset(ring,0,sizeof(ring));acquires=0;refusal=err;
        int ret=frame_context_init(ring,&av);
        printf("open %d => %d",err,ret);snapshot(ring);
        frame_context_free(ring);printf(" closed");snapshot(ring);putchar('\n');
    }
    for(int k=0;k<60;k++) {
        memset(ring,0,sizeof(ring));refusal=-1;
        decoder.fcs=ring;decoder.nb_fcs=k%6?3:1;decoder.nb_frames=k%7?10:0;
        decoder.vcl_unit_type=k%3?VVC_TRAIL_NUT:VVC_IDR_N_LP;
        const int i=k%decoder.nb_fcs;
        VVCFrameContext *target=&ring[i],*prev=&ring[(i+decoder.nb_fcs-1)%decoder.nb_fcs];
        if(frame_context_init(target,&av)<0)abort();
        if(prev!=target && frame_context_init(prev,&av)<0)abort();
        for(int n=0;n<4;n++) if((k+n)%3)setup_frame(&prev->DPB[2*n],n,(k+n)&1);
        if(target!=prev)setup_frame(&target->DPB[7],7,0);
        sps.bit_depth=8+(k&1)*2;target->ps.sps=&sps;
        target->sei.picture_hash.present=target->sei.frame_field_info.present=1;
        failed_service=k%9==0?1:k%8==1?2:0;
        refusal=k%5==0 ? k%4:-1;acquires=0;
        printf("setup %d",k);
        int ret=frame_context_setup(target,&decoder);
        printf(" => %d",ret);snapshot(target);printf(" previous");snapshot(prev);putchar('\n');
        target->ps.sps=NULL;
        frame_context_free(target);if(prev!=target)frame_context_free(prev);
    }
    return 0;
}
