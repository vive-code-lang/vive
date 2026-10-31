/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_LAYOUT_EXPORTS_H
#define VIVE_WV_LAYOUT_EXPORTS_H
#include <stdbool.h>
#include <stdint.h>
bool vive_wv_setup_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wv_default_layout(uint64_t handle, uint64_t count);
bool ff_vive_wv_mask_layout(uint64_t handle, uint64_t mask, uint64_t *count);
bool ff_vive_wv_clear_layout(uint64_t handle);
bool ff_vive_wv_previous_layout(uint64_t handle, uint64_t *channels, uint64_t *rate, uint64_t *different, uint64_t *had_dsd);
bool ff_vive_wv_install_layout(uint64_t handle, uint64_t rate, uint64_t format, uint64_t depth, uint64_t *result);
bool ff_vive_wv_frame_buffer(uint64_t handle, uint64_t samples, uint64_t *result);
bool ff_vive_wv_has_pool(uint64_t context, uint64_t *present, uint64_t *dsd);
bool ff_vive_wv_setup_log(uint64_t handle, uint64_t issue);
#endif
