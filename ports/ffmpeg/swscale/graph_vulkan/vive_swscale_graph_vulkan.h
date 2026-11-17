/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWSCALE_GRAPH_VULKAN_H
#define VIVE_SWSCALE_GRAPH_VULKAN_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_sws_vk_workgroup(uint64_t limit_x, uint64_t limit_y, uint64_t threads,
                           uint64_t *x, uint64_t *y);
bool vive_sws_vk_rect(uint64_t width, uint64_t height, uint64_t x, uint64_t y,
                      uint64_t *groups_x, uint64_t *groups_y);
bool vive_sws_vk_device(uint64_t state, uint64_t same_device, uint64_t needs_compiler);
bool vive_sws_vk_execute(uint64_t state, uint64_t transfer, uint64_t inputs, uint64_t outputs,
                         uint64_t read_map, uint64_t write_map, uint64_t width, uint64_t height,
                         uint64_t sub_x, uint64_t sub_y);
bool vive_sws_vk_shader(uint64_t state, uint8_t *digits, size_t bytes, uint64_t count,
                        uint64_t interlaced, uint64_t first_type);

bool ff_vive_sws_vk_device_step(uint64_t state, uint64_t step);
bool ff_vive_sws_vk_exec_step(uint64_t state, uint64_t phase, uint64_t role);
bool ff_vive_sws_vk_plane(uint64_t state, uint64_t action, uint64_t role, uint64_t binding,
                          uint64_t plane, uint64_t source, uint64_t width, uint64_t height);
bool ff_vive_sws_vk_text(uint64_t state, const uint8_t *bytes, size_t length);
bool ff_vive_sws_vk_chunk(uint64_t state, uint8_t *bytes, size_t capacity, uint64_t length);
bool ff_vive_sws_vk_operation(uint64_t state, uint64_t index, uint64_t *tag, uint64_t *kind,
                              uint64_t *elems, uint64_t *packed, uint64_t *frac, uint64_t *swizzle);
bool ff_vive_sws_vk_constant(uint64_t state, uint64_t index, uint64_t lane, uint64_t *n, uint64_t *den);
bool ff_vive_sws_vk_descriptor(uint64_t state, uint64_t output, uint64_t kind, uint64_t planes,
                               uint64_t components);
bool ff_vive_sws_vk_shader_step(uint64_t state, uint64_t step);
#endif
