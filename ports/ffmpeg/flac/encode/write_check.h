/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in the pinned stock encoder only by write_check.py. Its real
 * channel and predictor decisions supply identical inputs to both writers. */
#include "surface_writers.h"

static int compare_surface_frame(FlacEncodeContext *s, const AVPacket *pkt, int stock_size)
{
    uint8_t *buf = av_malloc(pkt->size);
    uint64_t expected, pos, written;
    av_assert0(buf);
    memset(buf, 0xcd, pkt->size);
    av_assert0(vive_flac_header_bits(s->frame.blocksize, s->samplerate, s->frame_count, &expected));
    av_assert0(expected == count_frame_header(s));
    av_assert0(vive_flac_write_header(buf, pkt->size, s->frame.blocksize, s->samplerate,
               s->channels, s->frame.ch_mode, s->bps_code, s->frame_count, &pos));
    av_assert0(expected == pos);
    for (int ch = 0; ch < s->channels; ch++) {
        FlacSubframe *sub = &s->frame.subframes[ch];
#define VIEW(a) (const uint8_t *)(a), sizeof(a)
        av_assert0(vive_flac_write_subframe(buf, pkt->size, VIEW(sub->residual),
                   VIEW(s->frame.samples_33bps), VIEW(sub->coefs), VIEW(sub->rc.params),
                   pos, s->frame.blocksize, sub->type_code, sub->obits, sub->wasted,
                   s->options.lpc_coeff_precision, sub->shift, sub->rc.coding_mode,
                   sub->rc.porder, HAVE_BIGENDIAN, &pos));
#undef VIEW
        fprintf(stderr, "wire-subframe %d %d %d %d\n", sub->type, sub->order, sub->obits, sub->rc.porder);
    }
    av_assert0(vive_flac_write_footer(buf, pkt->size, pos, &written));
    if (written != stock_size || memcmp(buf, pkt->data, stock_size)) {
        av_log(s->avctx, AV_LOG_ERROR, "FLAC writer mismatch at frame %u (%"PRIu64" vs %d bytes)\n",
               s->frame_count, written, stock_size);
        abort();
    }
    fprintf(stderr, "wire-frame %d\n", stock_size);
    av_free(buf);
    return stock_size;
}
