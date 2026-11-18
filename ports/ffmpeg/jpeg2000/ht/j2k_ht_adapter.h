/* SPDX-License-Identifier: LGPL-2.1-or-later AND BSD-3-Clause */
#ifdef VIVE_J2K_HT_LOCAL
#include VIVE_J2K_HT_LOCAL
#else
#include "j2k_ht.h"
#endif

int ff_jpeg2000_decode_htj2k(const Jpeg2000DecoderContext *s, Jpeg2000CodingStyle *codsty,
                             Jpeg2000T1Context *t1, Jpeg2000Cblk *cblk,
                             int width, int height, int M_b, uint8_t roi_shift)
{
    uint64_t reason, detail, zbp, plane, passes, prefix, valid;
    uint8_t cleanup_cursors[72] = {0}, refinement_cursors[48] = {0};
    uint8_t *scratch, *samples, *states;
    const size_t data_size = cblk->data_allocated;
    const size_t output_size = (size_t)t1->stride * height * sizeof(*t1->data);
    size_t pixels, quads;
    int ret = AVERROR_INVALIDDATA;

    av_assert0(width <= 1024U && height <= 1024U && width * height > 0 && width * height <= 4096);
    memset(t1->data, 0, output_size);
    memset(t1->flags, 0, (size_t)t1->stride * (height+2) * sizeof(*t1->flags));

    if (!vive_j2k_ht_header(cblk->data, data_size, cblk->npasses, (uint32_t)cblk->zbp,
                            (uint32_t)cblk->pass_lengths[0], (uint32_t)cblk->pass_lengths[1],
                            cblk->length, &reason, &detail, &zbp, &plane, &passes, &prefix))
        return AVERROR_INVALIDDATA;
    cblk->zbp = (int32_t)zbp;
    switch (reason) {
    case 1:
        return 0;
    case 2:
        av_log(s->avctx, AV_LOG_ERROR, "Cleanup pass length must be at least 2 bytes in length\n");
        return AVERROR_INVALIDDATA;
    case 3:
        return AVERROR_INVALIDDATA;
    case 4:
        avpriv_request_sample(s->avctx, "pLSB %d", (int)detail);
        return AVERROR_PATCHWELCOME;
    case 5:
        av_log(s->avctx, AV_LOG_ERROR, "Cleanup pass suffix length is invalid %d\n", (int)detail);
        return AVERROR_INVALIDDATA;
    }
    pixels = (width+4) * (height+4);
    quads = ((width+1)/2) * ((height+1)/2);
    scratch = av_mallocz(5 * (quads+pixels));
    if (!scratch)
        return AVERROR(ENOMEM);
    samples = scratch + 5*quads;
    states = samples + 4*pixels;
    if (!vive_j2k_ht_cleanup(cblk->data, data_size,
                             (const uint8_t *)dec_cxt_vlc_table0, sizeof(dec_cxt_vlc_table0),
                             (const uint8_t *)dec_cxt_vlc_table1, sizeof(dec_cxt_vlc_table1),
                             cleanup_cursors, sizeof(cleanup_cursors), scratch, 5*quads,
                             samples, 4*pixels, states, pixels, width, height, prefix,
                             cblk->pass_lengths[0], plane, cblk->zbp+2, HAVE_BIGENDIAN, &valid) || !valid) {
        av_log(s->avctx, AV_LOG_ERROR, "Bad HT cleanup segment\n");
        goto done;
    }
    if (passes > 1 &&
        !vive_j2k_ht_refine(cblk->data, data_size, refinement_cursors, sizeof(refinement_cursors),
                            samples, 4*pixels, states, pixels, width, height, cblk->pass_lengths[0],
                            cblk->pass_lengths[1], plane-1, cblk->modes & JPEG2000_CBLK_VSC, passes))
        goto done;
    if (vive_j2k_ht_reconstruct(samples, 4*pixels, (uint8_t *)t1->data, output_size,
                                width, height, t1->stride, M_b, roi_shift, HAVE_BIGENDIAN))
        ret = 1;
done:
    av_free(scratch);
    return ret;
}
