/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "jpeg_life_resources.h"

bool ff_vive_jlife_single_field(uint64_t job)
{
    av_log(jpeg_life_ctx(job), AV_LOG_INFO, "Single field\n");
    return true;
}

bool ff_vive_jlife_release(uint64_t job, uint64_t kind, uint64_t i)
{
    MJpegDecodeContext *s = jpeg_life_ctx(job)->priv_data;
    switch ((enum ViveJPEGRelease)kind) {
    case JPEG_RELEASE_PICTURE: av_frame_free(&s->picture); s->picture_ptr = NULL; break;
    case JPEG_RELEASE_SMV:     av_frame_free(&s->smv_frame); break;
    case JPEG_RELEASE_BUFFER:  av_freep(&s->buffer); break;
    case JPEG_RELEASE_STEREO:  av_freep(&s->stereo3d); break;
    case JPEG_RELEASE_LJPEG:   av_freep(&s->ljpeg_buffer); s->ljpeg_buffer_size = 0; break;
    case JPEG_RELEASE_BLOCKS:  av_freep(&s->blocks[i]); break;
    case JPEG_RELEASE_NNZ:     av_freep(&s->last_nnz[i]); break;
    case JPEG_RELEASE_EXIF:    av_exif_free(&s->exif_metadata); break;
    case JPEG_RELEASE_ICC:     reset_icc_profile(s); break;
    case JPEG_RELEASE_HW:      av_freep(&s->hwaccel_picture_private); break;
    case JPEG_RELEASE_JLS:     av_freep(&s->jls_state); break;
    }
    return true;
}

bool ff_vive_jlife_flush(uint64_t job, uint64_t got, uint64_t next)
{
    MJpegDecodeContext *s = jpeg_life_ctx(job)->priv_data;
    s->got_picture = got;
    s->smv_next_frame = next;
    av_frame_unref(s->smv_frame);
    return true;
}

av_cold int ff_mjpeg_decode_end(AVCodecContext *avctx)
{
    MJpegDecodeContext *s = avctx->priv_data;
    return vive_mjpeg_life_close((uintptr_t)avctx, (uintptr_t)s, s->interlaced, s->bottom_field,
                    s->interlace_polarity, s->got_picture, avctx->frame_num, MAX_COMPONENTS)
            ? 0 : AVERROR_INVALIDDATA;
}

static av_cold void decode_flush(AVCodecContext *avctx)
{
    (void)vive_mjpeg_life_flush((uintptr_t)avctx);
}
