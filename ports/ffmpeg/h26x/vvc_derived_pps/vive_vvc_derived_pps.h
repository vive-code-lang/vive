/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_DERIVED_PPS_H
#define VIVE_VVC_DERIVED_PPS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vvc_pps_axis(const uint8_t *sizes, size_t sizes_len, uint8_t *bounds, size_t bounds_len,
                       uint8_t *owners, size_t owners_len, uint64_t extent, uint64_t big_endian);
bool vive_vvc_pps_chroma(const uint8_t *cb, size_t cb_len, const uint8_t *cr, size_t cr_len,
                         const uint8_t *joint, size_t joint_len, uint8_t *offsets, size_t offsets_len);
bool vive_vvc_pps_decode(uint64_t job, uint8_t *seen, size_t seen_len, uint64_t nomem, uint64_t *status);
bool vive_vvc_pps_extent(uint64_t samples, uint64_t ctb_log, uint64_t cb_log, uint64_t pu_log,
                         uint64_t tu_log, uint64_t *ctbs, uint64_t *cbs, uint64_t *pus, uint64_t *tus,
                         uint64_t *units32, uint64_t *units64);
bool vive_vvc_pps_raster(uint8_t *addresses, size_t addresses_len, uint64_t offset, uint64_t x, uint64_t y,
                         uint64_t width, uint64_t height, uint64_t stride, uint64_t big_endian,
                         uint64_t *end_offset, uint64_t *ok);
bool vive_vvc_pps_release(uint64_t picture);

bool ff_vive_vpps_current(uint64_t job, uint64_t *same);
bool ff_vive_vpps_unref_syntax(uint64_t handle);
bool ff_vive_vpps_free_grid(uint64_t handle, uint64_t kind);
bool ff_vive_vpps_create(uint64_t job, uint64_t *made);
bool ff_vive_vpps_retain(uint64_t job);
bool ff_vive_vpps_publish(uint64_t job);
bool ff_vive_vpps_discard(uint64_t job);
bool ff_vive_vpps_chroma(uint64_t job);
bool ff_vive_vpps_geometry(uint64_t job, uint64_t *width, uint64_t *height, uint64_t *cw, uint64_t *ch,
                           uint64_t *log, uint64_t *min_cb);
bool ff_vive_vpps_shape(uint64_t job, uint64_t *columns, uint64_t *rows, uint64_t *tiles, uint64_t *slices_m1,
                        uint64_t *rect, uint64_t *one, uint64_t *info, uint64_t *delta);
bool ff_vive_vpps_alloc_grid(uint64_t job, uint64_t kind, uint64_t length, uint64_t *ok);
bool ff_vive_vpps_axis(uint64_t job, uint64_t axis);
bool ff_vive_vpps_tile(uint64_t job, uint64_t tx, uint64_t ty, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h);
bool ff_vive_vpps_boundary(uint64_t job, uint64_t axis, uint64_t index, uint64_t *start);
bool ff_vive_vpps_append(uint64_t job, uint64_t at, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                         uint64_t *end, uint64_t *ok);
bool ff_vive_vpps_slice(uint64_t job, uint64_t i, uint64_t *w, uint64_t *h, uint64_t *ctus, uint64_t *delta);
bool ff_vive_vpps_set_slice(uint64_t job, uint64_t i, uint64_t start, uint64_t count);
bool ff_vive_vpps_subpic(uint64_t job, uint64_t i, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h, uint64_t *treated);
bool ff_vive_vpps_set_subpic(uint64_t job, uint64_t i, uint64_t x, uint64_t y, uint64_t w, uint64_t h);
bool ff_vive_vpps_count(uint64_t job, uint64_t *m1);
bool ff_vive_vpps_wrap(uint64_t job, uint64_t *enabled, uint64_t *minus);
bool ff_vive_vpps_set_wrap(uint64_t job, uint64_t offset);
#endif
