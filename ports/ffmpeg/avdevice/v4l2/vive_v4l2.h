/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_V4L2_H
#define VIVE_V4L2_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_v4l2_entry(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_v4l2_out_close(uint64_t);
bool ff_vive_v4l2_out_get(uint64_t, uint64_t *);
bool ff_vive_v4l2_out_open(uint64_t, uint64_t *);
bool ff_vive_v4l2_out_resolve(uint64_t, uint64_t, uint64_t *);
bool ff_vive_v4l2_out_set(uint64_t, uint64_t, uint64_t *);
bool ff_vive_v4l2_out_stream(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_v4l2_out_streams(uint64_t, uint64_t *);
bool ff_vive_v4l2_out_write(uint64_t, uint64_t, uint64_t *);
bool vive_v4l2_format_match(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_v4l2_lookup(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_v4l2_output_close(uint64_t x0, uint64_t *result);
bool vive_v4l2_output_frame(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool vive_v4l2_output_open(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
