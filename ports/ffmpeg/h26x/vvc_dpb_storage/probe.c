/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/refs.h"
#include "libavcodec/thread.h"
#include "libavcodec/decode.h"
#include "libavutil/refstruct.h"

#define TEST(expr) do { if (!(expr)) { fprintf(stderr,"line %d: %s\n",__LINE__,#expr); exit(1); } } while (0)

enum Refusal { NONE, METADATA, PIXELS, LISTS, MOTION, TABLE, PROGRESS, HARDWARE };
static enum Refusal refused;
static int pools, steps, depth, hardware, pixels;
static uint64_t order;
static void step(enum Refusal e) { order = 8 * order + e; steps++; }

static int metadata(const AVCodecContext *ctx, AVFrame *f, enum AVFrameSideDataType type, AVBufferRef **buf)
{
    step(METADATA);
    if (refused == METADATA) return AVERROR(ENOMEM);
    return ff_frame_new_side_data_from_buf(ctx, f, type, buf);
}
static int get_picture(AVCodecContext *ctx, AVFrame *f,int flags)
{
    step(PIXELS);
    if (refused == PIXELS) return AVERROR(ENOMEM);
    f->width = 12; f->height = 8;
    f->format = depth == 8 ? AV_PIX_FMT_YUV420P : AV_PIX_FMT_YUV420P10;
    int r = av_frame_get_buffer(f, 32);
    if (r >= 0) {
        for (int i=0;i<AV_NUM_DATA_POINTERS && f->buf[i];i++) memset(f->buf[i]->data,0xa5,f->buf[i]->size);
        pixels++;
    }
    return r;
}
static void *get_lists(size_t size)
{
    step(LISTS);
    return refused == LISTS ? NULL : av_refstruct_allocz(size);
}
static void *get_pooled(AVRefStructPool *pool)
{
    enum Refusal which = pools++ ? TABLE : MOTION;
    step(which);
    return refused == which ? NULL : av_refstruct_pool_get(pool);
}
static void *get_progress(size_t size, unsigned flags, void *opaque,
                          void (*free_ref)(AVRefStructOpaque, void *))
{
    step(PROGRESS);
    return refused == PROGRESS ? NULL : av_refstruct_alloc_ext(size,flags,opaque,free_ref);
}
static int get_hw(AVCodecContext *ctx, void **dst)
{
    step(HARDWARE);
    if (refused == HARDWARE) return AVERROR(ENOMEM);
    *dst = av_refstruct_allocz(8);
    return *dst ? 0 : AVERROR(ENOMEM);
}

#define ff_frame_new_side_data_from_buf metadata
#define ff_thread_get_buffer get_picture
#define av_refstruct_allocz get_lists
#define av_refstruct_pool_get get_pooled
#define av_refstruct_alloc_ext get_progress
#define ff_hwaccel_frame_priv_alloc get_hw
#include "libavcodec/vvc/refs.c"
#undef ff_frame_new_side_data_from_buf
#undef ff_thread_get_buffer
#undef av_refstruct_allocz
#undef av_refstruct_pool_get
#undef av_refstruct_alloc_ext
#undef ff_hwaccel_frame_priv_alloc

static void start(enum Refusal f) { refused=f; pools=steps=0; order=0; }
static void check_empty(VVCFrame *f)
{
    TEST(!f->frame->buf[0] && !f->sps && !f->pps && !f->progress && !f->tab_dmvr_mvf &&
         !f->rpl && !f->rpl_tab && !f->hwaccel_picture_private && !f->nb_rpl_elems && !f->frame->nb_side_data);
}
static void alloc_cases(VVCContext *c, VVCFrameContext *fc, int fixed)
{
    VVCFrame *f=&fc->DPB[0];
    for (int fault=METADATA;fault<=HARDWARE;fault++) {
        fc->sei.common.lcevc.info = av_buffer_alloc(8);
        start(fault);
        TEST(!alloc_frame(c,fc));
        TEST(steps == fault);
        printf("refusal %d calls=%"PRIx64" source-side=%d\n",fault,order,!!fc->sei.common.lcevc.info);
        if (!fixed && fault <= PIXELS) {
            TEST(f->sps && f->pps && !av_refstruct_exclusive(fc->ps.sps) && !f->frame->buf[0]);
            ff_vvc_flush_dpb(fc);
            TEST(f->sps && f->pps);
            av_refstruct_unref(&f->sps); av_refstruct_unref(&f->pps);
            av_frame_unref(f->frame);
        } else {
            check_empty(f);
        }
        TEST(av_refstruct_exclusive(fc->ps.sps) && av_refstruct_exclusive(fc->ps.pps));
        av_buffer_unref(&fc->sei.common.lcevc.info);
        start(NONE);
        TEST(alloc_frame(c,fc) == f && pixels);
        TEST(f->rpl && f->nb_rpl_elems == 3 && f->ctb_count == 6 && !av_refstruct_exclusive(fc->ps.pps));
        for (int i=0;i<6;i++) TEST(f->rpl_tab[i] == f->rpl);
        TEST(f->scaling_win.left_offset == -4 && f->scaling_win.right_offset==2 &&
             f->scaling_win.top_offset==2 && f->scaling_win.bottom_offset==-2 && f->ref_width==14 && f->ref_height==8);
        TEST((f->frame->flags & (AV_FRAME_FLAG_TOP_FIELD_FIRST | AV_FRAME_FLAG_INTERLACED)) ==
             (AV_FRAME_FLAG_TOP_FIELD_FIRST | AV_FRAME_FLAG_INTERLACED));
        f->flags=VVC_FRAME_FLAG_OUTPUT|VVC_FRAME_FLAG_SHORT_REF|VVC_FRAME_FLAG_CORRUPT;
        VVCFrame *other=alloc_frame(c,fc);
        TEST(other==&fc->DPB[1]);
        other->flags=VVC_FRAME_FLAG_LONG_REF|VVC_FRAME_FLAG_CORRUPT;
        ff_vvc_clear_refs(fc);
        TEST(f->flags==(VVC_FRAME_FLAG_OUTPUT|VVC_FRAME_FLAG_CORRUPT));
        check_empty(other);
        f->frame_grain=av_frame_alloc(); TEST(f->frame_grain);
        f->frame_grain->buf[0]=av_buffer_alloc(2); f->needs_fg=1;
        ff_vvc_unref_frame(fc,f,VVC_FRAME_FLAG_OUTPUT); check_empty(f);
        TEST(!f->frame_grain->buf[0] && !f->needs_fg);
        av_frame_free(&f->frame_grain);
        TEST(av_refstruct_exclusive(fc->ps.pps));
    }
}

static void conceal(VVCContext *c,VVCFrameContext *fc,VVCSPS *sps)
{
    for (int d=8;d<=12;d+=2) for (int hw=0;hw<=1;hw++) {
        start(NONE); depth=d; hardware=hw;
        sps->bit_depth=d; sps->pixel_shift=d>8; c->avctx->hwaccel=hw ? (const AVHWAccel *)(uintptr_t)1 : NULL;
        VVCFrame *f=generate_missing_ref(c,fc,-7);
        TEST(f==fc->DPB && f->poc==-7 && f->sequence==c->seq_decode && f->flags==VVC_FRAME_FLAG_CORRUPT);
        TEST(f->progress && f->progress->progress[VVC_PROGRESS_MV]==INT_MAX && f->progress->progress[VVC_PROGRESS_PIXEL]==INT_MAX);
        unsigned neutral=1u<<(d-1);
        if (d==8 || hw) {
            for (int i=0;i<AV_NUM_DATA_POINTERS && f->frame->buf[i];i++){
                AVBufferRef *b=f->frame->buf[i];
                for (size_t j=0;j<b->size;j++) TEST(b->data[j]==(hw ? 0xa5 : neutral));
            }
        } else {
            for (int i=0;i<3;i++) {
                int width=12 >> sps->hshift[i], height=8 >> sps->vshift[i];
                for(int y=0;y<height;y++) {
                    uint8_t *row=f->frame->data[i]+y*f->frame->linesize[i];
                    for(int x=0;x<width;x++) TEST(AV_RN16(row+2*x)==neutral);
                    TEST(row[2*width]==0xa5);
                }
            }
        }
        printf("concealed %d bit hw=%d poc=%d flags=%u\n",d,hw,f->poc,f->flags);
        ff_vvc_flush_dpb(fc); check_empty(f);
    }
    c->avctx->hwaccel=NULL;
}

int main(int argc,char **argv)
{
    int fixed=argc>1 && atoi(argv[1]);
    VVCContext *c=av_mallocz(sizeof(*c)); VVCFrameContext *fc=av_mallocz(sizeof(*fc));
    VVCSPS *sps=av_refstruct_allocz(sizeof(*sps)); VVCPPS *pps=av_refstruct_allocz(sizeof(*pps));
    H266RawPPS *raw=av_mallocz(sizeof(*raw));
    TEST(c && fc && sps && pps && raw); fc->ps.sps=sps; fc->ps.pps=pps; pps->r=raw;
    c->avctx=avcodec_alloc_context3(NULL); TEST(c->avctx); c->current_frame.nb_units=3; c->seq_decode=17;
    raw->pps_pic_width_in_luma_samples=pps->width=12; raw->pps_pic_height_in_luma_samples=pps->height=8;
    raw->pps_scaling_win_left_offset=-2; raw->pps_scaling_win_right_offset=1;
    raw->pps_scaling_win_top_offset=1; raw->pps_scaling_win_bottom_offset=-1;
    pps->ctb_width=2; pps->ctb_height=3;
    sps->hshift[1]=sps->hshift[2]=sps->vshift[1]=sps->vshift[2]=1;
    depth=sps->bit_depth=8;
    fc->tab_dmvr_mvf_pool=av_refstruct_pool_alloc(16,0);
    fc->rpl_tab_pool=av_refstruct_pool_alloc(6*sizeof(RefPicListTab *),0);
    fc->sei.frame_field_info.present=1; fc->sei.frame_field_info.picture_struct=AV_PICTURE_STRUCTURE_TOP_FIELD;
    for(int i=0;i<FF_ARRAY_ELEMS(fc->DPB);i++){fc->DPB[i].frame=av_frame_alloc(); TEST(fc->DPB[i].frame);}
    alloc_cases(c,fc,fixed); conceal(c,fc,sps);
    for(int i=0;i<FF_ARRAY_ELEMS(fc->DPB);i++) av_frame_free(&fc->DPB[i].frame);
    av_refstruct_pool_uninit(&fc->tab_dmvr_mvf_pool); av_refstruct_pool_uninit(&fc->rpl_tab_pool);
    av_refstruct_unref(&fc->ps.sps); av_refstruct_unref(&fc->ps.pps); av_free(raw);
    avcodec_free_context(&c->avctx); av_free(c); av_free(fc);
    return 0;
}
