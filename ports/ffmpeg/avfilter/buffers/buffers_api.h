/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFILTER_BUFFERS_API_H
#define VIVE_AVFILTER_BUFFERS_API_H
#include <stdbool.h>
#include <stdint.h>

bool vive_buffer_source_add(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_buffer_source_close(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_buffer_sink_pull(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_buffer_sink_discard(uint64_t, uint64_t *);
bool vive_buffer_source_hardware_ref(uint64_t, uint64_t, uint64_t *);
bool vive_buffer_source_side_data(uint64_t, uint64_t, uint64_t, uint64_t *);

bool vfb_source_reset(uint64_t, uint64_t *, uint64_t *);
bool vfb_source_stamp(uint64_t, uint64_t, uint64_t *);
bool vfb_source_check(uint64_t, uint64_t, uint64_t *);
bool vfb_source_alloc(uint64_t *, uint64_t *);
bool vfb_source_move(uint64_t, uint64_t);
bool vfb_source_clone(uint64_t, uint64_t *, uint64_t *);
bool vfb_source_submit(uint64_t, uint64_t, uint64_t *);
bool vfb_source_end(uint64_t, uint64_t);
bool vfb_graph_step(uint64_t, uint64_t *, uint64_t *);
bool vfb_sink_cached(uint64_t, uint64_t *);
bool vfb_sink_consume(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vfb_sink_status(uint64_t, uint64_t *);
bool vfb_sink_wanted(uint64_t);
bool vfb_sink_request(uint64_t);
bool vfb_sink_park(uint64_t, uint64_t);
bool vfb_sink_ref(uint64_t, uint64_t, uint64_t *);
bool vfb_sink_deliver(uint64_t, uint64_t);
bool vfb_frame_free(uint64_t);
bool vfb_take_hw(uint64_t, uint64_t *);
bool vfb_ref_hw(uint64_t, uint64_t *, uint64_t *);
bool vfb_park_hw(uint64_t, uint64_t);
bool vfb_unref_hw(uint64_t);
bool vfb_take_side(uint64_t);
bool vfb_clone_side(uint64_t, uint64_t, uint64_t *);
bool vfb_park_side(uint64_t);
bool vfb_free_side(uint64_t);

static inline struct AVFilterContext *vfb_ctx(uint64_t h) { return (struct AVFilterContext *)(uintptr_t)h; }
static inline struct AVFrame *vfb_frame(uint64_t h) { return (struct AVFrame *)(uintptr_t)h; }

static inline bool vfb_result(int ret, uint64_t *why)
{
    if (ret >= 0)
        return true;
    *why = -(int64_t)ret;
    return false;
}
#endif
