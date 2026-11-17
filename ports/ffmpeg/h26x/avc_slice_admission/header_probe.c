/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile each unmodified private header parser in its own configured translation unit. */
#define VVAS_JOIN_(a,b) a##b
#define VVAS_JOIN(a,b) VVAS_JOIN_(a,b)
#define ff_h264_update_thread_context VVAS_JOIN(PROBE_PREFIX, update_thread)
#define ff_h264_update_thread_context_for_user VVAS_JOIN(PROBE_PREFIX, update_user)
#define ff_h264_queue_decode_slice VVAS_JOIN(PROBE_PREFIX, queue)
#define ff_h264_get_slice_type VVAS_JOIN(PROBE_PREFIX, type)
#define ff_h264_execute_decode_slices VVAS_JOIN(PROBE_PREFIX, execute)
#include "libavcodec/h264_slice.c"
#if PROBE_SURFACE != (defined(CONFIG_LIBVIVE_AVC_SLICE_ADMISSION) && CONFIG_LIBVIVE_AVC_SLICE_ADMISSION)
#error This comparison needs one registered Surface build and one stock build
#endif

int VVAS_JOIN(PROBE_PREFIX, header)(const H264Context *, H264SliceContext *, const H2645NAL *);
int VVAS_JOIN(PROBE_PREFIX, header)(const H264Context *h, H264SliceContext *sl, const H2645NAL *nal)
{
    return h264_slice_header_parse(h, sl, nal);
}

#if PROBE_SURFACE
int surface_ref_map(H264Context *, H264SliceContext *, uint8_t *, size_t, int, int, int);
int surface_ref_map(H264Context *h, H264SliceContext *sl, uint8_t *row, size_t bytes,
                    int list, int count, int big)
{
    FFViveAvcSlice slice = { .h = h, .sl = sl };
    return vive_avc_slice_ref_map(row, bytes, (uintptr_t)&slice, list, count,
                                  h->short_ref_count, h->long_ref_count, big);
}
#endif
