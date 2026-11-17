/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HWCONTEXT_DEVICE_API_H
#define VIVE_HWCONTEXT_DEVICE_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_hwreg_name(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_hwreg_parse(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool ff_hwd_backend_at(uint64_t, uint64_t *, uint64_t *);
bool vive_hwreg_next(uint64_t, uint64_t *);
bool ff_hwd_new(uint64_t *);
bool ff_hwd_alloc_bytes(uint64_t, uint64_t *);
bool ff_hwd_private_size(uint64_t, uint64_t *);
bool ff_hwd_set_private(uint64_t, uint64_t);
bool ff_hwd_wrap(uint64_t, uint64_t *);
bool ff_hwd_identify(uint64_t, uint64_t);
bool ff_hwd_uninit(uint64_t);
bool ff_hwd_user_free(uint64_t);
bool ff_hwd_release_parent(uint64_t);
bool ff_hwd_free_storage(uint64_t);
bool ff_hwd_can_init(uint64_t, uint64_t *);
bool ff_hwd_init(uint64_t, uint64_t *);
bool ff_hwd_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwd_derive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwd_parent(uint64_t, uint64_t *, uint64_t *);
bool ff_hwd_set_parent(uint64_t, uint64_t);
bool ff_hwd_retain(uint64_t, uint64_t *);
bool ff_hwd_release(uint64_t);
bool ff_hwd_publish(uint64_t, uint64_t);
bool vive_hwdev_alloc(uint64_t, uint64_t *);
bool vive_hwdev_destroy(uint64_t);
bool vive_hwdev_initialize(uint64_t, uint64_t *);
bool vive_hwdev_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hwdev_derive(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwd_config_size(uint64_t, uint64_t *);
bool ff_hwd_can_query(uint64_t, uint64_t *);
bool ff_hwd_constraints_new(uint64_t *);
bool ff_hwd_set_limits(uint64_t, uint64_t);
bool ff_hwd_query(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_hwd_release_formats(uint64_t, uint64_t);
bool ff_hwd_free(uint64_t);
bool ff_hwd_load(uint64_t, uint64_t *);
bool ff_hwd_free_slot(uint64_t);
bool vive_hwdev_config(uint64_t, uint64_t *);
bool vive_hwdev_constraints(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_hwdev_clear(uint64_t);
#endif
