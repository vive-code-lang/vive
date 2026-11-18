/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_setup.h>

typedef struct SwzRequest {
    SwsInternal *c;
    const SwsFilter *src, *dst;
    int cpu;
} SwzRequest;

typedef struct SwzAxis {
    int16_t **coeff;
    int32_t **pos;
    int *taps, step, src, dst;
    SwsVector *input, *output;
    int src_shift, dst_shift, src_pos, dst_pos;
} SwzAxis;

static SwzRequest *swz_request(uint64_t r) { return (SwzRequest *)(uintptr_t)r; }

bool ff_vive_swz_construct(uint64_t r, uint64_t vertical, uint64_t chroma, uint64_t flags,
                           uint64_t align, uint64_t unit, uint64_t *status)
{
    SwzRequest *p=swz_request(r);
    SwsInternal *c=p->c;
    SwsContext *s=&c->opts;
    SwzAxis axis[4] = {
        { &c->hLumFilter, &c->hLumFilterPos, &c->hLumFilterSize, c->lumXInc, s->src_w, s->dst_w,
          p->src->lumH, p->dst->lumH, 0, 0, 0, 0 },
        { &c->hChrFilter, &c->hChrFilterPos, &c->hChrFilterSize, c->chrXInc, c->chrSrcW, c->chrDstW,
          p->src->chrH, p->dst->chrH, c->chrSrcHSubSample, c->chrDstHSubSample, s->src_h_chr_pos, s->dst_h_chr_pos },
        { &c->vLumFilter, &c->vLumFilterPos, &c->vLumFilterSize, c->lumYInc, s->src_h, s->dst_h,
          p->src->lumV, p->dst->lumV, 0, 0, 0, 0 },
        { &c->vChrFilter, &c->vChrFilterPos, &c->vChrFilterSize, c->chrYInc, c->chrSrcH, c->chrDstH,
          p->src->chrV, p->dst->chrV, c->chrSrcVSubSample, c->chrDstVSubSample, s->src_v_chr_pos, s->dst_v_chr_pos },
    };
    SwzAxis *a=&axis[2*vertical+chroma];
    *status=(uint32_t)initFilter(a->coeff,a->pos,a->taps,a->step,a->src,a->dst,align,unit,flags,p->cpu,
                                a->input,a->output,s->scaler_params,
                                get_local_pos(c,a->src_shift,a->src_pos,vertical),
                                get_local_pos(c,a->dst_shift,a->dst_pos,vertical));
    return true;
}

bool ff_vive_swz_arrange(uint64_t r, uint64_t chroma, uint64_t *status)
{
#if defined(CONFIG_LIBVIVE_SWSCALE) && CONFIG_LIBVIVE_SWSCALE
    *status=0; /* The checked horizontal reader consumes the canonical rows. */
#else
    SwsInternal *c=swz_request(r)->c;
    *status=(uint32_t)ff_shuffle_filter_coefficients(c,
        chroma?c->hChrFilterPos:c->hLumFilterPos, chroma?c->hChrFilterSize:c->hLumFilterSize,
        chroma?c->hChrFilter:c->hLumFilter, chroma?c->chrDstW:c->opts.dst_w);
#endif
    return true;
}

bool ff_vive_swz_dither(uint64_t r, uint64_t index, uint64_t words, uint64_t *ready)
{
    SwsInternal *c=swz_request(r)->c;
    *ready=!!FF_ALLOCZ_TYPED_ARRAY(c->dither_error[index],words);
    return true;
}

bool ff_vive_swz_offsets(uint64_t r, uint64_t alpha, uint64_t offset, uint64_t double_offset)
{
    SwsInternal *c=swz_request(r)->c;
    c->needAlpha=alpha; c->uv_off=offset; c->uv_offx2=double_offset;
    return true;
}

static int swz_pair(SwzRequest *p, int vertical, int flags)
{
    uint64_t align,unit,status;
    int f=p->cpu;
    unsigned caps=!!X86_MMX(f) | (!!PPC_ALTIVEC(f)<<1) | (!!have_neon(f)<<2) |
                  ((!!have_lsx(f)||!!have_lasx(f))<<3);
    av_assert0(vive_swz_layout(vertical,caps,&align,&unit));
    av_assert0(vive_swz_pair((uintptr_t)p,vertical,(uint32_t)flags,align,unit,(uint32_t)RETCODE_USE_CASCADE,
                             (uint32_t)AVERROR(ENOMEM),&status));
    return (int)status;
}
