/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "ljpeg_scan.h"

bool ff_vive_jpeg_lossless_rgb_restart(uint64_t job, uint64_t *status, uint64_t *changed)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    int restart = 0;
    *status = (int64_t)ff_mjpeg_handle_restart(s, &restart);
    *changed = restart;
    return true;
}

bool ff_vive_jpeg_lossless_rgb_bits_left(uint64_t job, uint64_t *remaining)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    *remaining = (int64_t)get_bits_left(&s->gb);
    return true;
}

bool ff_vive_jpeg_lossless_rgb_exhausted(uint64_t job)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    av_log(s->avctx, AV_LOG_ERROR, "bitstream end in rgb_scan\n");
    return true;
}

bool ff_vive_jpeg_lossless_rgb_delta(uint64_t job, uint64_t component, uint64_t *status, uint64_t *value)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    int delta = 0;
    *status = (int64_t)mjpeg_decode_dc(s, s->dc_index[component], &delta);
    *value = (int64_t)delta;
    return true;
}

bool ff_vive_jpeg_lossless_rgb_publish(uint64_t job, uint64_t y, uint64_t width, uint64_t count,
                               uint64_t mapping, const uint8_t *src, size_t len, uint64_t *status)
{
    MJpegDecodeContext *s = (void *)(uintptr_t)job;
    AVFrame *frame = s->picture_ptr;
    uint8_t *row = frame->data[0] + (ptrdiff_t)y * s->linesize[0];
    if (s->interlaced && s->bottom_field)
        row += s->linesize[0] >> 1;
    return vive_jpeg_lossless_packed_row(src, len, row, FFABS((int64_t)frame->linesize[0]),
                                 width, s->nb_components, count, s->bits, s->rct,
                                 s->pegasus_rct, s->bayer, mapping, HAVE_BIGENDIAN, status);
}

static int ljpeg_decode_rgb_scan(MJpegDecodeContext *s)
{
    uint64_t width, mapping = 0, status;
    if (!vive_jpeg_lossless_rgb_layout(s->nb_components, s->nb_components_sos, s->bayer,
                               s->rct, s->pegasus_rct, s->h_max, s->v_max, s->lossless,
                               s->mb_width, &width))
        return AVERROR_INVALIDDATA;
    size_t bytes = (size_t)width * sizeof(*s->ljpeg_buffer);
    av_fast_malloc(&s->ljpeg_buffer, &s->ljpeg_buffer_size, bytes);
    if (!s->ljpeg_buffer)
        return AVERROR(ENOMEM);
    for (int component = 0; component < s->nb_components_sos; component++)
        mapping |= (uint64_t)s->comp_index[component] << (8 * component);
    s->restart_count = -1;
    if (!vive_jpeg_lossless_rgb_scan((uint8_t *)s->ljpeg_buffer, bytes, (uintptr_t)s, width,
                             s->mb_height, s->bits, s->Al, s->Ss, s->nb_components_sos,
                             s->bayer, mapping, HAVE_BIGENDIAN, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
