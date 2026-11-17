/* SPDX-License-Identifier: LGPL-2.1-or-later */
#if defined(J2K_MQ_COMMON)
void ff_mqc_init_contexts(MqcState *mq)
{
    av_assert0(vive_j2k_mq_reset(mq->cx_states, sizeof(mq->cx_states)));
}
#elif defined(J2K_MQ_DECODER)
void ff_mqc_initdec(MqcState *mq, uint8_t *bp, int raw, int reset)
{
    uint64_t address, code;
    if (reset)
        ff_mqc_init_contexts(mq);
    av_assert0(vive_j2k_mq_start_decode((uintptr_t)bp, &address, &code));
    mq->bp = (uint8_t *)(uintptr_t)address;
    mq->raw = raw;
    mq->c = code;
    mq->a = 0x8000;
}

int ff_mqc_decode(MqcState *mq, uint8_t *cx)
{
    uint64_t address, a, c, context, bit;
    av_assert0(vive_j2k_mq_decode((uintptr_t)mq->bp, mq->a, mq->c, *cx, ff_mqc_qe[*cx],
                                  ff_mqc_nmps[*cx], ff_mqc_nlps[*cx], mq->raw,
                                  &address, &a, &c, &context, &bit));
    mq->bp = (uint8_t *)(uintptr_t)address;
    mq->a = a;
    mq->c = c;
    *cx = context;
    return bit;
}
#elif defined(J2K_MQ_ENCODER)
void ff_mqc_initenc(MqcState *mq, uint8_t *bp)
{
    uint64_t address, count;
    ff_mqc_init_contexts(mq);
    av_assert0(vive_j2k_mq_start_encode((uintptr_t)bp, &address, &count));
    mq->bp = (uint8_t *)(uintptr_t)address;
    mq->bpstart = bp;
    mq->ct = count;
    mq->a = 0x8000;
    mq->c = 0;
}

void ff_mqc_encode(MqcState *mq, uint8_t *cx, int bit)
{
    uint64_t address, a, c, ct, context;
    av_assert0(vive_j2k_mq_encode((uintptr_t)mq->bp, mq->a, mq->c, mq->ct, *cx,
                                  ff_mqc_qe[*cx], ff_mqc_nmps[*cx], ff_mqc_nlps[*cx], bit,
                                  &address, &a, &c, &ct, &context));
    mq->bp = (uint8_t *)(uintptr_t)address;
    mq->a = a;
    mq->c = c;
    mq->ct = ct;
    *cx = context;
}

int ff_mqc_flush_to(MqcState *mq, uint8_t *dst, int *dst_len)
{
    uint64_t size, total;
    av_assert0(vive_j2k_mq_flush((uintptr_t)mq->bp, (uintptr_t)mq->bpstart, mq->a,
                                 mq->c, mq->ct, (uintptr_t)dst, &size, &total));
    *dst_len = size;
    return total;
}
#endif
