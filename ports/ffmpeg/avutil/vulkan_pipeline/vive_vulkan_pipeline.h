/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VULKAN_PIPELINE_H
#define VIVE_VULKAN_PIPELINE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vkpl_info(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkpl_range(uint64_t, uint64_t *, uint64_t *);
bool ff_vkpl_choose(uint64_t, uint64_t);
bool ff_vkpl_set_layout(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_pipeline_layout(uint64_t, uint64_t *);
bool ff_vkpl_shader_module(uint64_t, uint64_t *);
bool ff_vkpl_compute_pipeline(uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_shader_object(uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_binary_size(uint64_t, uint64_t *);
bool ff_vkpl_release_module(uint64_t);
bool ff_vkpl_error(uint64_t, uint64_t, uint64_t);
bool ff_vkpl_unsupported(uint64_t);
bool ff_vkpl_spec_begin(uint64_t, uint64_t *, uint64_t *);
bool ff_vkpl_spec_entry(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vkpl_spec_data(uint64_t, uint64_t, uint64_t);
bool ff_vkpl_spec_end(uint64_t);
bool ff_vkpl_inflate(uint64_t, uint64_t *);
bool ff_vkpl_release_payload(uint64_t);
bool ff_vkpl_sizes(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vkpl_success_name(uint64_t, uint64_t);
bool ff_vkpl_success_size(uint64_t, uint64_t, uint64_t);
bool ff_vkpl_success_end(uint64_t);
bool vive_vkpl_link(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_finish_source(uint64_t, uint64_t *, uint64_t *);
bool ff_vkpl_destroy_object(uint64_t);
bool ff_vkpl_destroy_pipeline(uint64_t);
bool ff_vkpl_destroy_layout(uint64_t);
bool ff_vkpl_descriptor_at(uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_destroy_descriptor(uint64_t, uint64_t);
bool vive_vkpl_release(uint64_t);
bool ff_vkpl_sampler_create(uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_sampler_error(uint64_t, uint64_t);
bool vive_vkpl_mode(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vkpl_sampler(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vkpl_push_count(uint64_t, uint64_t *);
bool ff_vkpl_push_record(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vkpl_push(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
