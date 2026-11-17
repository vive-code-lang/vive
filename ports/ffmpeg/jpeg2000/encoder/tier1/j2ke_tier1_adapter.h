/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Adapted from FFmpeg's JPEG 2000 encoder, copyright 2007 Kamil Nowosad. */
#include "j2ke_tier1.h"

bool ff_vive_j2ke_mq_bit(uint64_t coder, uint64_t context, uint64_t bit)
{
    MqcState *mq = (MqcState *)(uintptr_t)coder;
    ff_mqc_encode(mq, &mq->cx_states[context], bit);
    return true;
}

bool ff_vive_j2ke_flush_pass(uint64_t coder, uint8_t *passes, size_t bytes, uint64_t index,
                             uint64_t *total, uint64_t *tail)
{
    Jpeg2000Pass *p = (Jpeg2000Pass *)passes + index;
    *total = ff_mqc_flush_to((MqcState *)(uintptr_t)coder, p->flushed, &p->flushed_len);
    *tail = p->flushed_len;
    return true;
}

static av_cold void init_luts(void)
{
    ff_jpeg2000_init_tier1_luts();
}

static void encode_cblk(Jpeg2000EncoderContext *s, Jpeg2000T1Context *t1, Jpeg2000Cblk *cblk,
                        Jpeg2000Tile *tile, int width, int height, int bandpos, int lev)
{
    uint64_t planes, count;
    cblk->data[0] = 0;
    ff_mqc_initenc(&t1->mqc, cblk->data + 1);
    av_assert0(vive_j2ke_codeblock((uintptr_t)&t1->mqc,
                                   (uint8_t *)t1->data, sizeof(t1->data),
                                   (uint8_t *)t1->flags, sizeof(t1->flags),
                                   (uint8_t *)cblk->passes, JPEG2000_MAX_PASSES * sizeof(*cblk->passes),
                                   &ff_jpeg2000_sigctxno_lut[0][0], sizeof(ff_jpeg2000_sigctxno_lut),
                                   &ff_jpeg2000_sgnctxno_lut[0][0], sizeof(ff_jpeg2000_sgnctxno_lut),
                                   &ff_jpeg2000_xorbit_lut[0][0], sizeof(ff_jpeg2000_xorbit_lut),
                                   width, height, t1->stride, bandpos, sizeof(*cblk->passes),
                                   offsetof(Jpeg2000Pass, disto), HAVE_BIGENDIAN, &planes, &count));
    cblk->nonzerobits = planes;
    cblk->npasses = cblk->ninclpasses = count;
}
