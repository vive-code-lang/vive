/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_DERIVE_API_H
#define VIVE_VK_DERIVE_API_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vkderive_sources(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkderive_display_pci(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkderive_va_vendor(uint64_t, uint64_t *);
bool ff_vkderive_byte_at(uint64_t, uint64_t, uint64_t *);
bool ff_vkderive_report(uint64_t, uint64_t);
bool ff_vkderive_stat_node(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkderive_drm_device(uint64_t, uint64_t *);
bool ff_vkderive_drm_bus(uint64_t, uint64_t *);
bool ff_vkderive_drm_pci(uint64_t, uint64_t *);
bool ff_vkderive_drm_free(uint64_t);
bool ff_vkderive_cuda_uuid(uint64_t, uint64_t *);
bool ff_vkderive_create(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkderive_derive(uint64_t, uint64_t, uint64_t, uint64_t *);

#endif
