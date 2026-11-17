/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWBUFFER_API_H
#define VIVE_VK_HWBUFFER_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkhwb_description(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwb_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwb_policy(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwb_host_copy(uint64_t, uint64_t *);
bool ff_vkhwb_log_format(uint64_t);
bool ff_vkhwb_measure(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwb_region(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwb_alignment(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwb_pooled(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_buffer_count_limit(uint64_t *);
bool ff_vkhwb_buffer_at(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_import(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_offset(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_set_offset(uint64_t, uint64_t, uint64_t);
bool ff_vkhwb_release(uint64_t, uint64_t);
bool ff_vkhwb_cpu_plane(uint64_t, uint64_t, uint64_t);
bool ff_vkhwb_flush(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_log_flush(uint64_t, uint64_t, uint64_t);
bool ff_vkhwb_acquire(uint64_t);
bool ff_vkhwb_begin(uint64_t);
bool ff_vkhwb_add_frame(uint64_t, uint64_t *);
bool ff_vkhwb_add_software(uint64_t, uint64_t *);
bool ff_vkhwb_add_buffers(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwb_barrier(uint64_t, uint64_t);
bool ff_vkhwb_record_barrier(uint64_t);
bool ff_vkhwb_pitch(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwb_command_plane(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwb_submit(uint64_t, uint64_t *);
bool ff_vkhwb_wait(uint64_t);
bool ff_vkhwb_discard(uint64_t);
bool vive_vkhwb_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
