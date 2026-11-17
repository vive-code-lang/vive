/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_EVC_XEVE_H
#define VIVE_EVC_XEVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_xeve_config.h"

bool vive_evc_xeve_frame(uint64_t job, uint64_t *status);
bool vive_evc_xeve_close(uint64_t job, uint64_t *status);
bool vive_evc_xeve_copy(const uint8_t *src, size_t size, uint8_t *dst, size_t capacity);
bool ff_vive_xeve_frame_state(uint64_t job, uint64_t *mode, uint64_t *input, uint64_t *planes);
bool ff_vive_xeve_frame_force(uint64_t job, uint64_t *status);
bool ff_vive_xeve_frame_drain(uint64_t job);
bool ff_vive_xeve_frame_plane(uint64_t job, uint64_t i);
bool ff_vive_xeve_frame_input_pts(uint64_t job);
bool ff_vive_xeve_frame_push(uint64_t job, uint64_t *status);
bool ff_vive_xeve_frame_encode(uint64_t job, uint64_t *status, uint64_t *size);
bool ff_vive_xeve_frame_allocate(uint64_t job, uint64_t size, uint64_t *status);
bool ff_vive_xeve_frame_copy(uint64_t job, uint64_t size);
bool ff_vive_xeve_frame_times(uint64_t job);
bool ff_vive_xeve_frame_stats(uint64_t job, uint64_t *type, uint64_t *qp, uint64_t *scale);
bool ff_vive_xeve_frame_key(uint64_t job);
bool ff_vive_xeve_frame_add_stats(uint64_t job, uint64_t type, uint64_t quality);
bool ff_vive_xeve_frame_available(uint64_t job, uint64_t value);
bool ff_vive_xeve_frame_note(uint64_t job, uint64_t reason, uint64_t detail);
bool ff_vive_xeve_frame_has(uint64_t job, uint64_t *present);
bool ff_vive_xeve_frame_delete(uint64_t job);
bool ff_vive_xeve_frame_release(uint64_t job);
#endif
