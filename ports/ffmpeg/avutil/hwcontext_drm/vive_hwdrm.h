/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HWDRM_H
#define VIVE_HWDRM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_drm_access(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_drm_device_create(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_drm_device_drop(uint64_t);
bool vive_drm_buffer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_drm_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_drm_release(uint64_t);
bool vive_drm_transfer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_drm_map_from(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_drm_attach(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_drm_close(uint64_t);
bool ff_vive_drm_context_dims(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_drm_copy_pixels(uint64_t, uint64_t, uint64_t *);
bool ff_vive_drm_copy_props(uint64_t, uint64_t, uint64_t *);
bool ff_vive_drm_copy_size(uint64_t, uint64_t);
bool ff_vive_drm_descriptor(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_drm_fd(uint64_t, uint64_t *);
bool ff_vive_drm_frame_dims(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_drm_free_frame(uint64_t);
bool ff_vive_drm_free_record(uint64_t);
bool ff_vive_drm_free_version(uint64_t);
bool ff_vive_drm_keep(uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_map_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_map_fd(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_drm_new_formats(uint64_t, uint64_t *);
bool ff_vive_drm_new_frame(uint64_t *);
bool ff_vive_drm_new_record(uint64_t *);
bool ff_vive_drm_object(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_drm_open(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_drm_opened(uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_own_fd(uint64_t);
bool ff_vive_drm_plane(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_drm_plane_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_drm_pool_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_drm_publish_formats(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_publish_frame(uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_put_plane(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_region(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_drm_reject_device(uint64_t, uint64_t);
bool ff_vive_drm_remember(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_saved(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_drm_set_format(uint64_t, uint64_t);
bool ff_vive_drm_sync(uint64_t, uint64_t, uint64_t);
bool ff_vive_drm_unmap(uint64_t, uint64_t);
bool ff_vive_drm_version(uint64_t, uint64_t *);

#endif
