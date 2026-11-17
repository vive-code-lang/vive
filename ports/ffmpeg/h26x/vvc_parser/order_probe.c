/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/vvc_parser.c"

#if CONFIG_LIBVIVE_VVC_PARSER
bool vive_vvc_probe_order(uint64_t job, uint64_t *starts, uint64_t *key);
#endif

int main(void)
{
    const unsigned kinds[] = { VVC_TRAIL_NUT, VVC_RADL_NUT, VVC_RASL_NUT, VVC_IDR_W_RADL,
                               VVC_IDR_N_LP, VVC_CRA_NUT, VVC_GDR_NUT };
    const int anchors[] = { INT_MIN, -257, -16, -1, 0, 9, 257, INT_MAX };
    H266RawSPS *sps = av_mallocz(sizeof(*sps));
    H266RawSlice *slice = av_mallocz(sizeof(*slice));
    H266RawPictureHeader *ph = av_mallocz(sizeof(*ph));
    VVCParserContext ctx = { 0 };
    if (!sps || !slice || !ph)
        return 1;
    PuInfo info = { .sps = sps, .slice = slice, .ph = ph };
    for (int bits = 4; bits <= 16; bits += 4) {
        unsigned period = 1U << bits;
        sps->sps_log2_max_pic_order_cnt_lsb_minus4 = bits - 4;
        for (unsigned a = 0; a < FF_ARRAY_ELEMS(anchors); ++a) {
            unsigned prior = anchors[a] & (period - 1);
            for (int d = -1; d <= 1; ++d) {
                unsigned lows[] = { 0, period - 1, (prior + d) & (period - 1),
                                    (prior + period/2 + d) & (period - 1) };
                for (unsigned l = 0; l < FF_ARRAY_ELEMS(lows); ++l) {
                    ph->ph_pic_order_cnt_lsb = lows[l];
                    for (unsigned k = 0; k < FF_ARRAY_ELEMS(kinds); ++k) {
                        for (unsigned mode = 0; mode < 16; ++mode) {
                            ctx.au_detector = (AuDetector){ 1, anchors[a], anchors[a] };
                            slice->header.nal_unit_header.nal_unit_type = kinds[k];
                            slice->header.nal_unit_header.nuh_layer_id = (mode & 1) ? 0 : 2;
                            slice->header.nal_unit_header.nuh_temporal_id_plus1 = 1 + ((mode >> 1) & 1);
                            ph->ph_non_ref_pic_flag = (mode >> 2) & 1;
                            ph->ph_poc_msb_cycle_present_flag = mode >> 3;
                            ph->ph_poc_msb_cycle_val = a;
#if CONFIG_LIBVIVE_VVC_PARSER
                            FFViveVVCParser job = { .ctx = &ctx, .info = info };
                            uint64_t start, key;
                            if (!vive_vvc_probe_order((uintptr_t)&job, &start, &key))
                                return 1;
#else
                            int start = is_au_start(&ctx, &info, NULL);
#endif
                            const int state[] = { (int)start, ctx.au_detector.prev_layer_id,
                                                  ctx.au_detector.prev_poc, ctx.au_detector.prev_tid0_poc };
                            if (fwrite(state, sizeof(state), 1, stdout) != 1)
                                return 1;
                        }
                    }
                }
            }
        }
    }
    av_free(ph);
    av_free(slice);
    av_free(sps);
    return 0;
}
