/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MPV_RECONSTRUCT_LOCAL
#include VIVE_MPV_RECONSTRUCT_LOCAL
#else
#include "vive_mpv_reconstruct.h"
#endif
#include "libavutil/bswap.h"

static void mpv_predict_picture(MPVContext *s, uint8_t *dest[3], int dir, int mode)
{
    if (!mode)
        return;
    uint8_t **reference = dir ? s->next_pic.data : s->last_pic.data;
    if (s->avctx->lowres) {
        const h264_chroma_mc_func *pixels = mode == 3 ? s->h264chroma.avg_h264_chroma_pixels_tab :
                                                        s->h264chroma.put_h264_chroma_pixels_tab;
        MPV_motion_lowres(s, dest[0], dest[1], dest[2], dir, reference, pixels);
    } else {
        const op_pixels_func (*halves)[4] = mode == 3 ? s->hdsp.avg_pixels_tab :
                                            mode == 2 ? s->hdsp.put_no_rnd_pixels_tab : s->hdsp.put_pixels_tab;
        const qpel_mc_func (*quarters)[16] = mode == 3 ? s->qdsp.avg_qpel_pixels_tab :
                                             mode == 2 ? s->qdsp.put_no_rnd_qpel_pixels_tab : s->qdsp.put_qpel_pixels_tab;
        ff_mpv_motion(s, dest[0], dest[1], dest[2], dir, reference, halves, quarters);
    }
}

void ff_mpv_reconstruct_mb(MPVContext *s, int16_t block[][64])
{
    AVCodecContext *av = s->avctx;
    size_t cells = (size_t)s->mb_stride * s->mb_height;
    vive_mpv_mark_mb((uint8_t *)s->cur_pic.qscale_table, cells, s->mbskip_table, cells, s->mb_x, s->mb_y,
                     s->mb_stride, s->qscale, s->mb_skipped, s->cur_pic.reference);
    s->mb_skipped = 0;
    if (av->debug & FF_DEBUG_DCT_COEFF)
        debug_dct_coeffs(s, block);

    uint8_t *dest[] = {s->dest[0], s->dest[1], s->dest[2]};
    const int linesize = s->cur_pic.linesize[0], uvlinesize = s->cur_pic.linesize[1];
    const int early = s->out_format <= FMT_H261, exact = !CONFIG_SMALL && !av->lowres && early;
    uint64_t forward, backward, wait, last, next;
    vive_mpv_prediction((const uint8_t *)s->mv, sizeof(s->mv), s->mb_intra, s->mv_dir, exact, s->no_rounding,
                        s->pict_type, HAVE_THREADS && (av->active_thread_type & FF_THREAD_FRAME), s->mv_type,
                        s->picture_structure == PICT_FRAME, s->mcsel, s->quarter_sample, s->mb_y, s->mb_height,
                        HAVE_BIGENDIAN, &forward, &backward, &wait, &last, &next);
    if (wait & 1) ff_thread_progress_await(&s->last_pic.ptr->progress, last);
    if (wait & 2) ff_thread_progress_await(&s->next_pic.ptr->progress, next);
    mpv_predict_picture(s, dest, 0, forward);
    mpv_predict_picture(s, dest, 1, backward);

    uint64_t jobs[12][4], operation, count, width, stride, offset;
    if (!vive_mpv_residual((const uint8_t *)s->block_last_index, sizeof(s->block_last_index),
                           (uint8_t *)jobs, sizeof(jobs), s->mb_intra, !!s->dct_unquantize_inter, av->lowres, exact, early,
                           s->codec_id == AV_CODEC_ID_WMV2, CONFIG_MPEG4_DECODER && av->bits_per_raw_sample > 8,
                           CONFIG_GRAY && (av->flags & AV_CODEC_FLAG_GRAY), s->chroma_y_shift, s->chroma_x_shift,
                           s->interlaced_dct, linesize, uvlinesize, av->skip_idct, s->pict_type, HAVE_BIGENDIAN,
                           &operation, &count, &width, &stride, &offset))
        return;
#if CONFIG_WMV2_DECODER
    if (operation == 3) ff_wmv2_add_mb(s, block, dest[0], dest[1], dest[2]);
#endif
#if CONFIG_MPEG4_DECODER
    if (operation == 4) ff_mpeg4_decode_studio(s, dest[0], dest[1], dest[2], width, uvlinesize, (int)stride, (int)offset);
#endif
    for (unsigned j = 0; j < count; j++) {
        const uint64_t *job = jobs[j];
        int n = av_le2ne64(job[0]), plane = av_le2ne64(job[1]), line = (int)av_le2ne64(job[3]);
        uint8_t *pixels = dest[plane] + (ptrdiff_t)av_le2ne64(job[2]);
        if (operation >= 5) {
            int scale = plane ? s->chroma_qscale : s->qscale;
            if (operation == 5) s->dct_unquantize_intra(s, block[n], n, scale);
            else                s->dct_unquantize_inter(s, block[n], n, scale);
        }
        if (operation == 1 || operation == 5) s->idsp.idct_put(pixels, line, block[n]);
        else                                  s->idsp.idct_add(pixels, line, block[n]);
    }
}
