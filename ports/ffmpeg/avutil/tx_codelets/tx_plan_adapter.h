/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveTxPlan {
    AVTXContext *s;
    FFTXCodeletOptions *opts;
    const void *scale;
} ViveTxPlan;

static ViveTxPlan *vive_tx_plan(uint64_t opaque)
{
    return (ViveTxPlan *)(uintptr_t)opaque;
}

bool VIVE_TX_ROOT(vive_tx_plan_clear)(uint64_t handle)
{
    ff_tx_clear_ctx(vive_tx_plan(handle)->s);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_child)(uint64_t handle, uint64_t len, uint64_t inv, uint64_t flags,
                                     uint64_t direction, uint64_t *status)
{
    ViveTxPlan *plan = vive_tx_plan(handle);
    FFTXCodeletOptions opts = { .map_dir = direction };
    *status = (int64_t)ff_tx_init_subtx(plan->s, TX_TYPE(FFT), flags, &opts, len, inv, plan->scale);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_allocate)(uint64_t handle, uint64_t exp, uint64_t count, uint64_t *status)
{
    AVTXContext *s = vive_tx_plan(handle)->s;
    TXComplex **target = exp ? &s->exp : &s->tmp;
    *target = av_malloc(count * sizeof(**target));
    *status = *target ? 0 : (uint64_t)(int64_t)AVERROR(ENOMEM);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_map)(uint64_t handle, uint64_t mode, uint64_t n, uint64_t m, uint64_t *status)
{
    ViveTxPlan *p = vive_tx_plan(handle);
    int r;
    switch (mode) {
    case 0: r = ff_tx_gen_pfa_input_map(p->s, p->opts, n, m); break;
    case 1: r = ff_tx_gen_default_map(p->s, p->opts); break;
    case 2: r = ff_tx_gen_ptwo_revtab(p->s, p->opts); break;
    case 3: r = ff_tx_gen_inplace_map(p->s, n); break;
    default: r = ff_tx_gen_compound_mapping(p->s, p->opts, 0, n, m); break;
    }
    *status = (int64_t)r;
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_decompose)(uint64_t handle, uint64_t len, uint64_t inv,
                                        uint64_t *status, uint64_t *first)
{
    int lengths[TX_MAX_DECOMPOSITIONS];
    int r = ff_tx_decompose_length(lengths, TX_TYPE(FFT), len, inv);
    *status = (int64_t)r;
    *first = r > 0 ? lengths[0] : 0;
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_sizes)(uint64_t handle, uint64_t *first, uint64_t *second, uint64_t *inplace)
{
    AVTXContext *sub = vive_tx_plan(handle)->s->sub;
    *first = sub[0].len;
    *second = sub[1].len;
    *inplace = !!(sub[1].flags & AV_TX_INPLACE);
    return true;
}

bool VIVE_TX_ROOT(vive_tx_plan_flatten)(uint64_t handle, uint64_t n)
{
    AVTXContext *s = vive_tx_plan(handle)->s;
    return vive_tx_fft_flatten((const uint8_t *)s->sub[0].map, n * sizeof(int), (uint8_t *)s->map,
                               s->len * sizeof(int), (uint8_t *)s->tmp, n * sizeof(int), n, HAVE_BIGENDIAN);
}

static int vive_tx_plan_init(AVTXContext *s, FFTXCodeletOptions *opts, const void *scale,
                             unsigned mode, int length, int inverse, uint64_t flags)
{
    ViveTxPlan p = { s, opts, scale };
    uint64_t status;
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_init)((uintptr_t)&p, mode, length, inverse, flags, AV_TX_INPLACE,
                                             FF_TX_OUT_OF_PLACE, FF_TX_PRESHUFFLE, FF_TX_MAP_GATHER,
                                             FF_TX_MAP_SCATTER, (uint64_t)(int64_t)AVERROR(ENOMEM), &status));
    return (int)status;
}
