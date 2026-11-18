/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEVICE_H
#define VIVE_DEVICE_H
#include <stdint.h>
#include <stdbool.h>

bool vive_device_register(uint64_t, uint64_t);
bool vive_device_category(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_device_next(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_device_message(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_device_free_list(uint64_t);
bool vive_device_list(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_device_list_context(uint64_t, uint64_t, uint64_t *);
bool vive_device_input_context(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_device_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_device_install(uint64_t, uint64_t);
bool ff_vive_device_messages(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_device_deliver(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_device_listers(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_device_allocate_list(uint64_t, uint64_t *);
bool ff_vive_device_clear_slot(uint64_t);
bool ff_vive_device_enumerate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_device_get_list(uint64_t, uint64_t *);
bool ff_vive_device_count(uint64_t, uint64_t *);
bool ff_vive_device_drop_entry(uint64_t, uint64_t);
bool ff_vive_device_drop_list(uint64_t);
bool ff_vive_device_make_context(uint64_t, uint64_t, uint64_t *);
bool ff_vive_device_copy_options(uint64_t);
bool ff_vive_device_apply_options(uint64_t, uint64_t *);
bool ff_vive_device_list_context(uint64_t, uint64_t *);
bool ff_vive_device_drop_options(uint64_t);
bool ff_vive_device_drop_context(uint64_t);
bool ff_vive_devctx_allocate(uint64_t *);
bool ff_vive_devctx_clear(uint64_t);
bool ff_vive_devctx_find(uint64_t, uint64_t *);
bool ff_vive_devctx_inspect(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_devctx_bind(uint64_t, uint64_t);
bool ff_vive_devctx_private(uint64_t, uint64_t, uint64_t *);
bool ff_vive_devctx_defaults(uint64_t);
bool ff_vive_devctx_free(uint64_t);
bool ff_vive_devctx_publish(uint64_t, uint64_t);
#endif
