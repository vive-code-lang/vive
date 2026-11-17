/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_CUDA_API_H
#define VIVE_VK_CUDA_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkcuda_cached(uint64_t, uint64_t *);
bool ff_vkcuda_cache_ref(uint64_t, uint64_t *);
bool ff_vkcuda_platform(uint64_t *);
bool ff_vkcuda_vk_export(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkcuda_keep_handle(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkcuda_cu_import(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_close_fd(uint64_t);
bool ff_vkcuda_image_count(uint64_t, uint64_t *);
bool ff_vkcuda_image_layout(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkcuda_pixel_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vkcuda_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkcuda_map_array(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_array_level(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_free_internal(uint64_t);
bool ff_vkcuda_prepare(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_ctx_push(uint64_t, uint64_t *);
bool ff_vkcuda_ctx_pop(uint64_t);
bool ff_vkcuda_timeline(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_fence_params(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkcuda_sem_wait(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_plane_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_sem_signal(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_set_timeline(uint64_t, uint64_t, uint64_t);
bool ff_vkcuda_drop_output(uint64_t);
bool ff_vkcuda_copied(uint64_t, uint64_t);
bool vive_vkcuda_transfer(uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_cached_planes(uint64_t, uint64_t *);
bool ff_vkcuda_resource(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkcuda_destroy(uint64_t, uint64_t, uint64_t);
bool ff_vkcuda_unref_cache(uint64_t);
bool vive_vkcuda_release(uint64_t, uint64_t);

#endif
