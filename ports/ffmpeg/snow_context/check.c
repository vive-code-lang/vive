/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/snow.h"
#include "libavutil/avassert.h"
#include "libavutil/internal.h"
#include "libavutil/mem.h"
#include "libavutil/log.h"
#include "libavutil/thread.h"

/* Observe allocations made by each context without changing libavutil's own
 * internals. The failed call remains in the trace, including its byte size. */
typedef struct Trace { size_t count, bytes[192]; } Trace;
static Trace trace;
static int fail_at;
static int refuse(size_t bytes)
{
    av_assert0(trace.count < FF_ARRAY_ELEMS(trace.bytes));
    trace.bytes[trace.count++]=bytes;
    return fail_at && trace.count==fail_at;
}
static void *observed_calloc(size_t n, size_t width)
{ return refuse(n*width) ? NULL : av_calloc(n,width); }
static AVFrame *observed_frame(void)
{ return refuse(SIZE_MAX) ? NULL : av_frame_alloc(); }
static void reset_trace(int failure) { memset(&trace,0,sizeof(trace)); fail_at=failure; }

static void unused_half(uint8_t *a,const uint8_t *b,ptrdiff_t stride,int height) { }
static void init_qpel(SnowContext *s) { ff_h264qpel_init(&s->h264qpel,8); }
#define ff_snow_reset_contexts stock_snow_reset_contexts
#define ff_snow_alloc_blocks stock_snow_alloc_blocks
#define ff_snow_common_init stock_snow_common_init
#define ff_snow_common_init_after_header stock_snow_common_init_after_header
#define ff_snow_frames_prepare stock_snow_frames_prepare
#define ff_snow_common_end stock_snow_common_end
#define av_calloc observed_calloc
#define av_frame_alloc observed_frame
#include "originals.h"
#include "snow_context_adapter.h"
#undef av_calloc
#undef av_frame_alloc

#define COMPARE(CALL, CHECKED, FAIL_AT) do { \
    reset_trace(FAIL_AT); int a_status=(CALL); Trace original=trace; \
    reset_trace(FAIL_AT); int b_status=(CHECKED); \
    av_assert0(a_status==b_status && !memcmp(&trace,&original,sizeof(trace))); \
} while (0)

static void equal_state(const SnowContext *a, const SnowContext *b)
{
#define SAME(field) av_assert0(a->field==b->field)
#define PRESENT(field) av_assert0(!!a->field==!!b->field)
    SAME(b_width); SAME(b_height); SAME(max_ref_frames); SAME(ref_frames); SAME(spatial_decomposition_count);
    PRESENT(block); PRESENT(scratchbuf); PRESENT(spatial_dwt_buffer); PRESENT(spatial_idwt_buffer);
    PRESENT(temp_dwt_buffer); PRESENT(temp_idwt_buffer); PRESENT(run_buffer);
    PRESENT(current_picture); PRESENT(mconly_picture);
    for (int i=0; i<MAX_REF_FRAMES; i++) PRESENT(last_picture[i]);
    for (int plane=0; plane<MAX_PLANES; plane++) {
        SAME(plane[plane].width); SAME(plane[plane].height);
        for (int l=0; l<MAX_DECOMPOSITIONS; l++) for (int o=0; o<4; o++) {
            const SubBand *x=&a->plane[plane].band[l][o], *y=&b->plane[plane].band[l][o];
            av_assert0(x->level==y->level && x->stride==y->stride && x->stride_line==y->stride_line &&
                       x->width==y->width && x->height==y->height && x->buf_x_offset==y->buf_x_offset &&
                       x->buf_y_offset==y->buf_y_offset && !!x->x_coeff==!!y->x_coeff);
            av_assert0(!!x->parent==!!y->parent && !!x->buf==!!y->buf && !!x->ibuf==!!y->ibuf);
            if (x->parent) av_assert0(x->parent==&a->plane[plane].band[l-1][o] && y->parent==&b->plane[plane].band[l-1][o]);
            if (x->buf && a->spatial_dwt_buffer) av_assert0(x->buf-a->spatial_dwt_buffer==y->buf-b->spatial_dwt_buffer);
            if (x->ibuf && a->spatial_idwt_buffer) av_assert0(x->ibuf-a->spatial_idwt_buffer==y->ibuf-b->spatial_idwt_buffer);
        }
    }
#undef SAME
#undef PRESENT
}

static void reset_models(SnowContext *a, SnowContext *b)
{
    for (int p=0;p<MAX_PLANES;p++) for (int l=0;l<MAX_DECOMPOSITIONS;l++) for (int o=0;o<4;o++) {
        SubBand *x=&a->plane[p].band[l][o],*y=&b->plane[p].band[l][o];
        memset(x->state,13,sizeof(x->state)); memset(y->state,13,sizeof(y->state));
    }
    ff_snow_reset_contexts(a); ff_vive_sctx_reset(b);
    av_assert0(!memcmp(a->header_state,b->header_state,sizeof(a->header_state)) && !memcmp(a->block_state,b->block_state,sizeof(a->block_state)));
    for (int p=0;p<MAX_PLANES;p++) for (int l=0;l<MAX_DECOMPOSITIONS;l++) for (int o=0;o<4;o++) {
        SubBand *x=&a->plane[p].band[l][o],*y=&b->plane[p].band[l][o];
        av_assert0(!memcmp(x->state,y->state,sizeof(x->state)));
    }
}

static unsigned references(SnowContext *a,SnowContext *b)
{
    /* Canonical frame IDs survive pointer rotation; av_frame_unref clears the
     * tags of the reused frame and releases its refcounted data. */
    unsigned cases=0;
    for (int n=1;n<=MAX_REF_FRAMES;n++) for (int flags=0;flags<32;flags++) {
        for (int j=0;j<2;j++) {
            SnowContext *s=j?b:a; s->max_ref_frames=n; s->keyframe=flags&1;
            for (int i=0;i<=MAX_REF_FRAMES;i++) {
                AVFrame *f=i<MAX_REF_FRAMES?s->last_picture[i]:s->current_picture;
                av_frame_unref(f); f->pts=100+i;
                if ((flags&2) || i<(flags>>3)) { f->buf[0]=av_buffer_alloc(1); f->data[0]=f->buf[0]->data; }
                if ((flags&4) && i==(flags>>3)) f->flags|=AV_FRAME_FLAG_KEY;
            }
        }
        COMPARE(ff_snow_frames_prepare(a),ff_vive_sctx_prepare(b),0);
        av_assert0(a->ref_frames==b->ref_frames);
        for (int i=0;i<=MAX_REF_FRAMES;i++) {
            AVFrame *x=i<MAX_REF_FRAMES?a->last_picture[i]:a->current_picture;
            AVFrame *y=i<MAX_REF_FRAMES?b->last_picture[i]:b->current_picture;
            av_assert0(x->pts==y->pts && x->flags==y->flags && !!x->data[0]==!!y->data[0]);
        }
        cases++;
    }
    return cases;
}

int main(void)
{
    unsigned headers=0,frames=0;
    av_log_set_level(AV_LOG_FATAL);
    int scales[MAX_REF_FRAMES][MAX_REF_FRAMES];
    snow_static_init(); memcpy(scales,ff_scale_mv_ref,sizeof(scales)); memset(ff_scale_mv_ref,0,sizeof(scales));
    ff_vive_sctx_scales(); av_assert0(!memcmp(scales,ff_scale_mv_ref,sizeof(scales)));
    for (int failure=0;failure<=15;failure++) {
        SnowContext *a=calloc(1,sizeof(*a)),*b=calloc(1,sizeof(*b));
        AVCodecContext ca={.width=65,.height=49,.priv_data=a},cb={.width=65,.height=49,.priv_data=b};
        COMPARE(ff_snow_common_init(&ca),ff_vive_sctx_init(&cb),failure); equal_state(a,b);
        if (!failure) {
            for (int q=0;q<48;q++) {
                a->nb_planes=b->nb_planes=1+q%4;
                a->chroma_h_shift=b->chroma_h_shift=q%3;
                a->chroma_v_shift=b->chroma_v_shift=(q/3)%3;
                a->spatial_decomposition_count=b->spatial_decomposition_count=1+q%6;
                a->current_picture->linesize[0]=b->current_picture->linesize[0]=q&1 ? 389 : -97;
                for (int fail=0;fail<25;fail++) {
                    COMPARE(ff_snow_common_init_after_header(&ca),ff_vive_sctx_headers(&cb),fail);
                    equal_state(a,b); headers++;
                }
                a->block_max_depth=b->block_max_depth=q&1;
                COMPARE(ff_snow_alloc_blocks(a),ff_vive_sctx_blocks(b),q%3==0); equal_state(a,b);
            }
            /* Existing scratch storage makes the frame's line size irrelevant. */
            AVFrame *ac=a->current_picture, *bc=b->current_picture;
            a->current_picture=b->current_picture=NULL;
            COMPARE(ff_snow_common_init_after_header(&ca),ff_vive_sctx_headers(&cb),0);
            a->current_picture=ac; b->current_picture=bc;
            equal_state(a,b); reset_models(a,b); frames=references(a,b);
        }
        ff_snow_common_end(a); ff_vive_sctx_end(b); equal_state(a,b);
        free(a);free(b);
    }
    printf("16 initialization/failure states, %u subband layouts and retries, %u frame rotations matched FFmpeg\n",headers,frames);
}
