/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPLAY_VULKAN_RENDERER_H
#define VIVE_FFPLAY_VULKAN_RENDERER_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_play_vk_factory(uint64_t enabled, uint64_t *address);
bool vive_play_vk_create(uint64_t job, uint64_t external, uint64_t nomem, uint64_t patchwelcome, uint64_t *status);
bool vive_play_vk_destroy(uint64_t ctx);
bool vive_play_vk_display(uint64_t job, uint64_t nomem, uint64_t noimpl, uint64_t external, uint64_t *status);
bool vive_play_vk_resize(uint64_t r, uint64_t w, uint64_t h, uint64_t external, uint64_t *status);
bool vive_play_vk_numeric_option(const uint8_t *value, size_t length, uint64_t *enabled);
#endif
