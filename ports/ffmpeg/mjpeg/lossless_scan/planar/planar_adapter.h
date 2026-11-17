/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "planar_vive.h"

typedef struct LJPEGPlanarScan {
    MJpegDecodeContext *s;
    AVBufferRef *plane[MAX_COMPONENTS];
    int error;
} LJPEGPlanarScan;

bool ff_vive_ljp_planar_restart(uint64_t job, uint64_t *restart, uint64_t *available)
{
    LJPEGPlanarScan *scan = (LJPEGPlanarScan *)(uintptr_t)job;
    int restarted, ret = ff_mjpeg_handle_restart(scan->s, &restarted);
    if (ret < 0) {
        scan->error = ret;
        return false;
    }
    *restart = restarted;
    *available = get_bits_left(&scan->s->gb) > 0;
    return true;
}

bool ff_vive_ljp_planar_eof(uint64_t job)
{
    LJPEGPlanarScan *scan = (LJPEGPlanarScan *)(uintptr_t)job;
    av_log(scan->s->avctx, AV_LOG_ERROR, "bitstream end in yuv_scan\n");
    return false;
}

bool ff_vive_ljp_planar_residual(uint64_t job, uint64_t table, uint64_t *error)
{
    LJPEGPlanarScan *scan = (LJPEGPlanarScan *)(uintptr_t)job;
    int dc, ret = mjpeg_decode_dc(scan->s, table, &dc);
    if (ret < 0) {
        scan->error = ret;
        return false;
    }
    *error = (int64_t)dc;
    return true;
}

bool ff_vive_ljp_planar_bind(uint64_t job, uint64_t component, uint64_t mx, uint64_t my,
                             uint64_t top, uint64_t left, uint64_t storage, uint64_t shift,
                             uint64_t mask)
{
    LJPEGPlanarScan *scan = (LJPEGPlanarScan *)(uintptr_t)job;
    MJpegDecodeContext *s = scan->s;
    unsigned c = s->comp_index[component];
    AVBufferRef *ref = scan->plane[component];
    if (!ref)
        return false;
    return vive_jpeg_lossless_planar_component(ref->data, ref->size, job,
               (uintptr_t)s->picture_ptr->data[c] - (uintptr_t)ref->data, (int64_t)s->linesize[c],
               s->width, s->height, s->h_scount[component], s->v_scount[component],
               s->nb_blocks[component], s->dc_index[component], mx, my, top, left,
               storage, shift, mask, s->Ss, HAVE_BIGENDIAN, s->interlaced && s->bottom_field);
}

static int ljpeg_decode_yuv_scan(MJpegDecodeContext *s)
{
    LJPEGPlanarScan scan = { .s = s, .error = AVERROR_INVALIDDATA };
    for (int i = 0; i < s->nb_components_sos; i++)
        scan.plane[i] = av_frame_get_plane_buffer(s->picture_ptr, s->comp_index[i]);
    s->restart_count = -1;
    return vive_jpeg_lossless_planar_scan((uintptr_t)&scan, s->mb_width, s->mb_height,
               s->nb_components_sos, s->bits, s->Al) ? 0 : scan.error;
}
