/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define VIVE_FITS_DECODER
#include "fits_registry.h"
#include "fits_numeric.h"
#include VIVE_FITS_DECODE_BODY
#include "fits_view.h"

typedef struct FITSDecode {
    AVCodecContext *ctx;
    AVPacket *in;
    AVFrame *out;
    int *got;
    FITSHeader header;
    VivePlaneView planes[4];
} FITSDecode;

static inline bool fits_reason(int ret, uint64_t *reason)
{
    if (ret >= 0) return true;
    *reason = (int64_t)ret;
    return false;
}
static inline bool ff_fits_decode_init(uint64_t job, uint64_t state)
{
    return avpriv_fits_header_init(&((FITSDecode *)(uintptr_t)job)->header, state) == 0;
}

static inline bool ff_fits_warn_blank(uint64_t job)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    av_log(s->ctx, AV_LOG_WARNING, "Ignoring BLANK for floating BITPIX %d\n", s->header.bitpix);
    return true;
}

static inline bool ff_fits_decode_card(uint64_t job, uint64_t offset, uint64_t *ended, uint64_t *reason)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    AVDictionary **metadata = &s->out->metadata;
    int ret = avpriv_fits_header_parse_line(s->ctx, &s->header, s->in->data+offset, &metadata);
    if (!fits_reason(ret, reason)) return false;
    *ended = ret;
    return true;
}
static inline bool ff_fits_shape(uint64_t job, uint64_t *axes, uint64_t *w, uint64_t *h, uint64_t *planes,
                                 uint64_t *bits, uint64_t *rgb)
{
    FITSHeader *f = &((FITSDecode *)(uintptr_t)job)->header;
    *axes = f->naxis; *w = f->naxisn[0]; *h = f->naxisn[1]; *planes = f->naxisn[2];
    *bits = (int64_t)f->bitpix; *rgb = f->rgb;
    return true;
}
static inline bool ff_fits_controls(uint64_t job, uint64_t *missing, uint64_t *blank, uint64_t *haslo, uint64_t *hashi,
                                    uint64_t *lo, uint64_t *hi, uint64_t *bscale, uint64_t *bzero)
{
    FITSHeader *f = &((FITSDecode *)(uintptr_t)job)->header;
    *missing = f->blank_found; *blank = f->blank_found ? f->blank : 0;
    *haslo = f->data_min_found; *hashi = f->data_max_found;
    *lo = f->data_min_found ? av_double2int(f->data_min) : 0;
    *hi = f->data_max_found ? av_double2int(f->data_max) : 0;
    *bscale = av_double2int(f->bscale); *bzero = av_double2int(f->bzero);
    return true;
}
static inline bool ff_fits_configure(uint64_t job, uint64_t w, uint64_t h, uint64_t planes,
                                     uint64_t depth, uint64_t *reason)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    uint64_t format;
    if (!vive_fits_output_format(planes, depth, HAVE_BIGENDIAN, &format))
        return fits_reason(AVERROR_INVALIDDATA, reason);
    s->ctx->pix_fmt = format;
    return fits_reason(ff_set_dimensions(s->ctx,w,h),reason);
}
static inline bool ff_fits_frame_acquire(uint64_t job, uint64_t *reason)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    return fits_reason(ff_get_buffer(s->ctx,s->out,0),reason);
}

static inline bool fits_project_output(FITSDecode *s, uint64_t count, uint64_t row, uint64_t h,
                                       enum VivePlaneAccess access)
{
    for (unsigned i = 0; i < count; ++i) {
        VivePlaneView *v = &s->planes[i];
        if (!ff_vive_project_plane(v,s->out,i,row,h,access))
            return false;
        size_t span = (v->rows-1) * FFABS((int64_t)v->stride) + v->width;
        FFViveOverlapView r = ff_vive_overlap_view((const uint8_t *)v->low,span,s->in->data,s->in->size);
        if (r.shared && !vive_byte_rows_readable((uintptr_t)v->top-v->low,r.before,r.before+r.shared,r.after,
                                                row,h,(int64_t)v->stride))
            return false;
        for (unsigned k = 0; k < i; ++k) {
            VivePlaneView *a = &s->planes[k];
            uint64_t relation;
            if (!vive_byte_rows_relation(a->low,row,h,FFABS((int64_t)a->stride),
                                         v->low,row,h,FFABS((int64_t)v->stride),&relation) || relation==2)
                return false;
        }
    }
    return true;
}
static inline bool ff_fits_frame_planes(uint64_t job, uint64_t count, uint64_t row, uint64_t h, uint64_t *reason)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    if (av_frame_is_writable(s->out)) {
        if (fits_project_output(s,count,row,h,VIVE_PLANE_WRITE))
            return true;
    } else if (fits_project_output(s,count,row,h,VIVE_PLANE_READ)) {
        int ret = av_frame_make_writable(s->out);
        if (!fits_reason(ret,reason)) return false;
        if (fits_project_output(s,count,row,h,VIVE_PLANE_WRITE))
            return true;
    }
    return fits_reason(AVERROR_INVALIDDATA,reason);
}
static inline bool ff_fits_row(uint64_t job, uint64_t i, uint64_t y, uint64_t offset, uint64_t len,
                               uint64_t step, uint64_t bits, uint64_t rgb, uint64_t missing, uint64_t blank,
                               uint64_t low, uint64_t factor)
{
    FITSDecode *s = (FITSDecode *)(uintptr_t)job;
    const FITSContext *opts = s->ctx->priv_data;
    const VivePlaneView *v = &s->planes[i];
    return vive_fits_decode_row(s->in->data+offset,len,v->top+(int64_t)y*v->stride,v->width,bits,
                                step,rgb,HAVE_BIGENDIAN,missing,blank,opts->blank_val,low,factor);
}
static inline bool ff_fits_frame_publish(uint64_t job)
{
    *((FITSDecode *)(uintptr_t)job)->got = 1;
    return true;
}
static inline bool ff_fits_frame_discard(uint64_t job)
{
    av_frame_unref(((FITSDecode *)(uintptr_t)job)->out);
    return true;
}
static int fits_decode_frame(AVCodecContext *ctx, AVFrame *out, int *got, AVPacket *in)
{
    if (in->buf) {
        size_t offset = (uintptr_t)in->data-(uintptr_t)in->buf->data;
        if (offset>in->buf->size || (size_t)in->size>in->buf->size-offset)
            return AVERROR_INVALIDDATA;
    }
    FITSDecode s = { .ctx = ctx, .in = in, .out = out, .got = got };
    uint64_t code;
    return vive_fits_decode_frame((uintptr_t)&s,in->data,in->size,AVERROR_INVALIDDATA,&code) ? (int)(int64_t)code : AVERROR_BUG;
}
