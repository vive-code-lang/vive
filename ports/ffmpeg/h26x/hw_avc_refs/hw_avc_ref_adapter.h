/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hw_avc_refs.h>

static void HWA_DEFAULT_REFS(AVCodecContext *avctx, FFHWBaseEncodePicture *pic,
                             FFHWBaseEncodePicture **rpl0, FFHWBaseEncodePicture **rpl1,
                             int *rpl_size)
{
    const HWA_PICTURE *current = pic->codec_priv;
    const FFHWBaseEncodePicture *prev = pic->prev;
    FFHWBaseEncodePicture **const lists[] = { rpl0, rpl1 };
    int32_t fields[MAX_DPB_SIZE][2];
    uint8_t order[2][MAX_DPB_SIZE];
    uint64_t nb_lists;
    av_assert0(prev);
    const int n = prev->nb_dpb_pics;
    for (int i = 0; i < n; i++) {
        const HWA_PICTURE *ref = prev->dpb[i]->codec_priv;
        av_assert0(ref->frame_num < current->frame_num);
        fields[i][0] = ref->frame_num;
        fields[i][1] = ref->pic_order_cnt;
    }
    av_assert0(vive_hwa_ref_lists((const uint8_t *)fields, n * sizeof(fields[0]),
                                  order[0], n, order[1], n, n, pic->type, current->pic_order_cnt,
                                  HAVE_BIGENDIAN, &nb_lists));
    for (unsigned lx = 0; lx < nb_lists; lx++) {
        av_log(avctx, AV_LOG_DEBUG, "Default RefPicList%d for fn=%d/poc=%d:", lx,
               current->frame_num, current->pic_order_cnt);
        for (int i = 0; i < n; i++) {
            const int row = order[lx][i];
            lists[lx][i] = prev->dpb[row];
            av_log(avctx, AV_LOG_DEBUG, "  fn=%d/poc=%d", fields[row][0], fields[row][1]);
        }
        av_log(avctx, AV_LOG_DEBUG, "\n");
    }
    *rpl_size = n;
}

#undef HWA_PICTURE
#undef HWA_DEFAULT_REFS
