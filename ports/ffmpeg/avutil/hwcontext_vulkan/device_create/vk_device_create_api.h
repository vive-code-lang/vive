/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_DEVICE_CREATE_API_H
#define VIVE_VK_DEVICE_CREATE_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkdcn_release_name(uint64_t, uint64_t);
bool ff_vkdcn_free_ptr(uint64_t);
bool vive_vkdcn_release(uint64_t, uint64_t);
bool ff_vkdcn_count_optional(uint64_t, uint64_t *);
bool ff_vkdcn_optional_name(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_allocate_names(uint64_t, uint64_t *);
bool ff_vkdcn_put_name(uint64_t, uint64_t, uint64_t);
bool ff_vkdcn_set_count(uint64_t, uint64_t);
bool vive_vkdcn_optional(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_memory_count(uint64_t, uint64_t *);
bool ff_vkdcn_memory_type(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdcn_msg_count(uint64_t, uint64_t *);
bool ff_vkdcn_log_message(uint64_t, uint64_t, uint64_t);
bool ff_vkdcn_log_label(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkdcn_debug_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdcn_errors(uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdcn_special(uint64_t, uint64_t *);
bool ff_vkdcn_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_enumerate(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_properties(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_property(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_requested(uint64_t, uint64_t *);
bool ff_vkdcn_debug_option(uint64_t, uint64_t *);
bool ff_vkdcn_debug_number(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdcn_duplicate(uint64_t, uint64_t *);
bool ff_vkdcn_token(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_grow(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcn_enable(uint64_t, uint64_t, uint64_t);
bool ff_vkdcn_publish(uint64_t, uint64_t, uint64_t);
bool ff_vkdcn_mode(uint64_t, uint64_t);
bool ff_vkdcn_report(uint64_t, uint64_t, uint64_t);
bool vive_vkdcn_extensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkdcn_layers(uint64_t, uint64_t *);
bool ff_vkdci_loader_count(uint64_t *);
bool ff_vkdci_open_loader(uint64_t, uint64_t, uint64_t *);
bool ff_vkdci_set_proc(uint64_t);
bool ff_vkdci_loader_error(uint64_t, uint64_t *);
bool ff_vkdci_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vkdci_functions(uint64_t, uint64_t, uint64_t *);
bool ff_vkdci_layers(uint64_t, uint64_t *, uint64_t *);
bool ff_vkdci_extensions(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdci_validation(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkdci_portability(uint64_t *);
bool ff_vkdci_extension_name(uint64_t, uint64_t, uint64_t *);
bool ff_vkdci_portable(uint64_t);
bool ff_vkdci_create(uint64_t, uint64_t *);
bool ff_vkdci_message(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdci_messenger(uint64_t);
bool ff_vkdci_enabled_layers(uint64_t, uint64_t *, uint64_t *);
bool vive_vkdci_instance(uint64_t, uint64_t *);
bool ff_vkdcs_errors(uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdcs_enumerate(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdcs_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkdcs_drm_enabled(uint64_t, uint64_t *);
bool ff_vkdcs_with_drm(uint64_t, uint64_t);
bool ff_vkdcs_query(uint64_t, uint64_t);
bool ff_vkdcs_criteria(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdcs_uuid_equal(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcs_drm_numbers(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkdcs_name_contains(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcs_ids(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vkdcs_apply(uint64_t, uint64_t);
bool ff_vkdcs_report(uint64_t, uint64_t, uint64_t);
bool ff_vkdcs_type(uint64_t, uint64_t, uint64_t *);
bool ff_vkdcs_device_line(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkdcs_select(uint64_t, uint64_t *);
#endif
