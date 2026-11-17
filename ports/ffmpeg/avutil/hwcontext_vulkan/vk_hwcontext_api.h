/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VK_HWCONTEXT_API_H
#define VIVE_VK_HWCONTEXT_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vk_hwqueue_api.h"
#include "vk_hwsync_api.h"
#include "vk_hwhost_api.h"
#include "vk_hwbuffer_api.h"
#include "vk_hwfeature_api.h"
#include "vk_drm_api.h"
#include "vk_cuda_api.h"
#include "vk_pool_api.h"
#include "vk_device_create_api.h"
#include "vk_ds_api.h"
#include "vk_derive_api.h"
#include "vk_hwopen_api.h"
#include "vk_hwroute_api.h"
bool vive_vkhwf_lookup(uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_vkhwf_choose(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t *);
bool vive_vkhwf_constraints(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkhwf_transfer_formats(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkhwf_allocate_frame(uint64_t *);
bool ff_vkhwf_description(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwf_separate(uint64_t, uint64_t, uint64_t *);
bool ff_vkhwf_features(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkhwf_usage(uint64_t, uint64_t *);
bool ff_vkhwf_put_format(uint64_t, uint64_t, uint64_t);
bool ff_vkhwf_put_properties(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkhwf_masks(uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwf_device_policy(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkhwf_catalog_at(uint64_t, uint64_t *, uint64_t *);
bool ff_vkhwf_allocate_list(uint64_t, uint64_t *);
bool ff_vkhwf_list_write(uint64_t, uint64_t, uint64_t);
bool ff_vkhwf_constraints_list(uint64_t, uint64_t, uint64_t);
bool ff_vkhwf_set_limits(uint64_t, uint64_t, uint64_t);
bool ff_vkhwf_publish(uint64_t, uint64_t);
bool ff_vkhwf_frame_new(uint64_t *);
bool ff_vkhwf_private_new(uint64_t, uint64_t *);
bool ff_vkhwf_mutex_init(uint64_t, uint64_t *);
bool ff_vkhwf_free(uint64_t);
#endif
