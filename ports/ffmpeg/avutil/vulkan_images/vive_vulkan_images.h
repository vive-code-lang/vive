/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_IMAGES_H
#define VIVE_VULKAN_IMAGES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vkimg_rgb(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vkimg_aspect(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkimg_perm(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkimg_label(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool ff_vki_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vki_physical(uint64_t, uint64_t, uint64_t *);
bool ff_vki_constants(uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vki_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vki_bad_format(uint64_t, uint64_t);
bool ff_vki_driver_error(uint64_t, uint64_t);
bool ff_vki_output(uint64_t, uint64_t *);
bool ff_vki_publish_aspect(uint64_t, uint64_t);
bool ff_vki_reserve(uint64_t, uint64_t *);
bool ff_vki_handle_at(uint64_t, uint64_t, uint64_t *);
bool ff_vki_record_count(uint64_t, uint64_t);
bool ff_vki_owned_count(uint64_t, uint64_t *);
bool ff_vki_destroy_view(uint64_t, uint64_t, uint64_t);
bool ff_vki_free_views(uint64_t);
bool ff_vki_context(uint64_t, uint64_t *);
bool ff_vki_wrap(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vki_add_dep(uint64_t, uint64_t, uint64_t *);
bool ff_vki_unref(uint64_t);
bool ff_vki_publish(uint64_t, uint64_t, uint64_t);
bool vive_vkimg_one(uint64_t, uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_vkimg_dispose(uint64_t, uint64_t);
bool vive_vkimg_many(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool ff_vki_barrier_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vki_dependency(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vki_from_dep(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vki_from_image(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vki_put_barrier(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vki_remember(uint64_t, uint64_t);
bool vive_vkimg_barrier(uint64_t);
#endif
