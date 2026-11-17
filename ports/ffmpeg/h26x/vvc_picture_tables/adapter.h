/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_picture_tables.h"
typedef uint64_t TWord;
typedef struct VVCTablePlan {
    VVCFrameContext *fc;
    struct { void **ptr; size_t bytes; } fields[32];
    unsigned count;
} VVCTablePlan;
static inline VVCTablePlan *vtp(TWord h) { return (VVCTablePlan *)(uintptr_t)h; }
bool ff_vive_vtab_ctu(TWord h, TWord *n, TWord *log, TWord *prev, TWord *area)
{
    VVCFrameContext *f = vtp(h)->fc;
    *n = f->ps.pps ? f->ps.pps->ctb_count : 0;
    *log = f->ps.sps ? f->ps.sps->ctb_log2_size_y : 0;
    *prev = f->tab.sz.ctu_count;
    *area = f->tab.sz.ctu_size;
    return true;
}
bool ff_vive_vtab_grid(TWord h,TWord scale,TWord *w,TWord *height,TWord *prev)
{
    VVCFrameContext *f = vtp(h)->fc;
    const VVCPPS *p = f->ps.pps;
    if (scale == 0) {
        *w = p ? p->min_cb_width : 0; *height = p ? p->min_cb_height : 0; *prev = f->tab.sz.pic_size_in_min_cb;
    } else if (scale == 1) {
        *w = p ? p->min_pu_width : 0; *height = p ? p->min_pu_height : 0; *prev = f->tab.sz.pic_size_in_min_pu;
    } else {
        *w = p ? p->min_tu_width : 0; *height = p ? p->min_tu_height : 0; *prev = f->tab.sz.pic_size_in_min_tu;
    }
    return true;
}
bool ff_vive_vtab_picture(TWord h,TWord *w,TWord *height,TWord *cw,TWord *ch,TWord *colour,TWord *wide)
{
    VVCFrameContext *f = vtp(h)->fc;
    const VVCPPS *p = f->ps.pps;
    const VVCSPS *s = f->ps.sps;
    *w = p ? p->width : 0; *height = p ? p->height : 0;
    *cw = p ? p->ctb_width : 0; *ch = p ? p->ctb_height : 0;
    *colour = s ? s->r->sps_chroma_format_idc : 0; *wide = s ? s->pixel_shift : 0;
    return true;
}
bool ff_vive_vtab_old_picture(TWord h,TWord *w,TWord *height,TWord *cw,TWord *ch,TWord *colour,TWord *wide)
{
    VVCFrameContext *f = vtp(h)->fc;
    *w = f->tab.sz.width; *height = f->tab.sz.height; *cw = f->tab.sz.ctu_width; *ch = f->tab.sz.ctu_height;
    *colour = f->tab.sz.chroma_format_idc; *wide = f->tab.sz.pixel_shift;
    return true;
}
bool ff_vive_vtab_shifts(TWord h,TWord c,TWord *x,TWord *y)
{
    const VVCSPS *s = vtp(h)->fc->ps.sps;
    *x = s ? s->hshift[c] : 0; *y = s ? s->vshift[c] : 0; return true;
}
bool ff_vive_vtab_ibc(TWord h,TWord *side,TWord *enabled)
{
    const VVCSPS *s = vtp(h)->fc->ps.sps;
    *side = s ? s->ctb_size_y : 0; *enabled = s ? s->r->sps_ibc_enabled_flag : 0; return true;
}
bool ff_vive_vtab_set_ibc(TWord h,TWord width) { vtp(h)->fc->tab.sz.ibc_buffer_width=width; return true; }
bool ff_vive_vtab_table(TWord h,TWord field,TWord i,TWord j,TWord count)
{
    VVCTablePlan *p = vtp(h); VVCFrameContext *f=p->fc;
    void **slot; size_t unit;
#define FIELD(id, name) case id: slot=(void **)&f->tab.name; unit=sizeof(*f->tab.name); break
    switch(field) {
    FIELD(0,cus); FIELD(1,ctus); FIELD(2,deblock); FIELD(3,sao); FIELD(4,alf);
    FIELD(5,slice_idx); FIELD(6,coeffs); FIELD(7,imf); FIELD(8,cb_width[i]);
    FIELD(9,skip); FIELD(10,ipm); FIELD(11,cqt_depth[i]); FIELD(12,cb_pos_x[i]); FIELD(13,cb_pos_y[i]);
    FIELD(14,cb_height[i]); FIELD(15,cp_mv[i]); FIELD(16,cpm[i]); FIELD(17,pcmf[i]); FIELD(18,qp[i]);
    FIELD(19,iaf); FIELD(20,msf); FIELD(21,mmi); FIELD(22,mvf); FIELD(23,tu_joint_cbcr_residual_flag);
    FIELD(24,tu_coded_flag[i]); FIELD(25,bs[i][j]); FIELD(26,tb_width[i]); FIELD(27,tb_height[i]);
    FIELD(28,max_len_p[i]); FIELD(29,max_len_q[i]); FIELD(30,sao_pixel_buffer_h[i]);
    FIELD(31,sao_pixel_buffer_v[i]); FIELD(32,alf_pixel_buffer_h[i][j]); FIELD(33,alf_pixel_buffer_v[i][j]);
    FIELD(34,msm[i]); FIELD(35,ispmf); FIELD(36,ibc_vir_buf[i]); default: av_unreachable("invalid VVC picture table");
    }
#undef FIELD
    p->fields[p->count].ptr=slot;
    p->fields[p->count++].bytes=unit*count;
    return true;
}
bool ff_vive_vtab_bind_cus(TWord h,TWord n)
{
    return ff_vive_vtab_table(h,0,0,0,n);
}
bool ff_vive_vtab_bind_slice(TWord h,TWord n)
{
    return ff_vive_vtab_table(h,5,0,0,n);
}
bool ff_vive_vtab_bind_pixel(TWord h,TWord plane,TWord vertical,TWord alf,TWord side,TWord n)
{
    return ff_vive_vtab_table(h,30+2*alf+vertical,plane,side,n);
}
bool ff_vive_vtab_bind_ibc(TWord h,TWord plane,TWord n)
{
    return ff_vive_vtab_table(h,36,plane,0,n);
}
bool ff_vive_vtab_owner_count(TWord h,TWord n)
{
    vtp(h)->fc->tab.sz.ctu_count=n;
    return true;
}
bool ff_vive_vtab_release(TWord h,TWord i) { av_freep(vtp(h)->fields[i].ptr); return true; }
bool ff_vive_vtab_allocate(TWord h,TWord i,TWord zero,TWord *ok)
{
    VVCTablePlan *p=vtp(h);
    if (!p->fields[i].bytes) { *ok=1; return true; }
    *p->fields[i].ptr=zero?av_mallocz(p->fields[i].bytes):av_malloc(p->fields[i].bytes);
    *ok=*p->fields[i].ptr!=NULL; return true;
}
bool ff_vive_vtab_zero(TWord h,TWord i)
{
    VVCTablePlan *p=vtp(h); if(p->fields[i].bytes) memset(*p->fields[i].ptr,0,p->fields[i].bytes); return true;
}
bool ff_vive_vtab_count(TWord h,TWord *n) { *n=vtp(h)->count; return true; }
bool ff_vive_vtab_clear(TWord h) { vtp(h)->count=0; return true; }
bool ff_vive_vtab_cus(TWord h,TWord *n) { VVCFrameContext *f=vtp(h)->fc; *n=f->tab.cus?f->tab.sz.ctu_count:0; return true; }
bool ff_vive_vtab_free_ctu(TWord h,TWord i) { ff_vvc_ctu_free_cus(&vtp(h)->fc->tab.cus[i]); return true; }
bool ff_vive_vtab_init_slices(TWord h,TWord n)
{
    VVCFrameContext *f=vtp(h)->fc; memset(f->tab.cus,0,n*sizeof(*f->tab.cus));
    memset(f->tab.slice_idx,-1,n*sizeof(*f->tab.slice_idx)); return true;
}
bool ff_vive_vtab_drop_pool(TWord h,TWord motion)
{
    VVCFrameContext *f=vtp(h)->fc; av_refstruct_pool_uninit(motion?&f->tab_dmvr_mvf_pool:&f->rpl_tab_pool); return true;
}
bool ff_vive_vtab_new_pool(TWord h,TWord motion,TWord n,TWord *ok)
{
    VVCFrameContext *f=vtp(h)->fc; AVRefStructPool **slot=motion?&f->tab_dmvr_mvf_pool:&f->rpl_tab_pool;
    *slot=av_refstruct_pool_alloc(n*(motion?sizeof(MvField):sizeof(RefPicListTab)),motion?AV_REFSTRUCT_POOL_FLAG_ZERO_EVERY_TIME:0);
    *ok=*slot!=NULL;return true;
}
bool ff_vive_vtab_publish(TWord h,TWord count,TWord square,TWord cb,TWord pu,TWord tu)
{
    VVCFrameContext *f=vtp(h)->fc;const VVCPPS *p=f->ps.pps;const VVCSPS *s=f->ps.sps;
    f->tab.sz.ctu_count=count; f->tab.sz.ctu_size=square;
    f->tab.sz.pic_size_in_min_cb=cb; f->tab.sz.pic_size_in_min_pu=pu; f->tab.sz.pic_size_in_min_tu=tu;
    f->tab.sz.width=p->width; f->tab.sz.height=p->height; f->tab.sz.ctu_width=p->ctb_width; f->tab.sz.ctu_height=p->ctb_height;
    f->tab.sz.chroma_format_idc=s->r->sps_chroma_format_idc; f->tab.sz.pixel_shift=s->pixel_shift;return true;
}
bool ff_vive_vtab_clear_sizes(TWord h)
{ VVCFrameContext *f=vtp(h)->fc;memset(&f->tab.sz,0,sizeof(f->tab.sz));return true; }
static int pic_arrays_init(VVCContext *s,VVCFrameContext *fc)
{
    VVCTablePlan p={.fc=fc};TWord status;
    return vive_vvc_table_prepare((uintptr_t)&p,AVERROR(ENOMEM),&status)?(int)status:AVERROR_INVALIDDATA;
}
static void pic_arrays_free(VVCFrameContext *fc) { VVCTablePlan p={.fc=fc};vive_vvc_table_free((uintptr_t)&p); }
int ff_vvc_per_frame_init(VVCFrameContext *fc)
{
    VVCTablePlan p={.fc=fc};TWord status;
    return vive_vvc_table_zero((uintptr_t)&p,&status)?(int)status:AVERROR_INVALIDDATA;
}
