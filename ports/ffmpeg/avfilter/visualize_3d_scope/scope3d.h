/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SCOPE3D_H
#define VIVE_SCOPE3D_H
#include <stddef.h>
#include "picture_flow_api.h"
VIVE_PICTURE_FLOW_API(a3dscope);

bool v3d_allocate(uint64_t);
bool v3d_camera(uint64_t);
bool v3d_channels(uint64_t, uint64_t, uint64_t *);
bool v3d_clear(uint64_t);
bool v3d_context(uint64_t, uint64_t *);
bool v3d_deliver(uint64_t, uint64_t *);
bool v3d_free_slot(uint64_t, uint64_t);
bool v3d_keep(uint64_t, uint64_t);
bool v3d_metadata(uint64_t, uint64_t);
bool v3d_move_slot(uint64_t, uint64_t, uint64_t);
bool v3d_plot(uint64_t, uint64_t, uint64_t);
bool v3d_release_output(uint64_t);
bool v3d_release_raw(uint64_t);
bool vive_a3dscope_camera(const uint8_t *p0, size_t n0, uint8_t *p1, size_t n1, uint64_t, uint64_t, uint64_t);
bool vive_a3dscope_clear(uint8_t *p0, size_t n0, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_a3dscope_close(uint64_t);
bool vive_a3dscope_picture(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_a3dscope_plot(const uint8_t *p0, size_t n0, const uint8_t *p1, size_t n1, uint8_t *p2, size_t n2, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
