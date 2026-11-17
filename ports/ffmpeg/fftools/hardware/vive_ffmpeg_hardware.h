/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HARDWARE_H
#define VIVE_FFMPEG_HARDWARE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffmpeg_hw_by_type(uint64_t type, uint64_t *result);
bool vive_ffmpeg_hw_by_name(uint64_t name, uint64_t *result);
bool vive_ffmpeg_hw_add(uint64_t *result);
bool vive_ffmpeg_hw_default_name(uint64_t type, uint64_t *result);
bool vive_ffmpeg_hw_for_filter(uint64_t *result);
bool vive_ffmpeg_hw_free_all(void);
bool vive_ffmpeg_hw_parse(uint64_t ctx, const uint8_t *arg, size_t arg_size, uint64_t target, uint64_t nomem, uint64_t invalid, uint64_t *result);
bool vive_ffmpeg_hw_from_type(uint64_t ctx, uint64_t type, uint64_t device, uint64_t target, uint64_t nomem, uint64_t *result);

bool vhw_copy_field(uint64_t ctx, uint64_t field, uint64_t start, uint64_t n, uint64_t *address);
bool vhw_lookup_type(uint64_t name, uint64_t *type);
bool vhw_default_name(uint64_t type, uint64_t *name);
bool vhw_remember_name(uint64_t ctx, uint64_t name);
bool vhw_suffix(uint64_t ctx, uint64_t pos, uint64_t *address);
bool vhw_parse_options(uint64_t ctx, uint64_t pos, uint64_t *code);
bool vhw_create(uint64_t ctx, uint64_t type, uint64_t device, uint64_t *code);
bool vhw_derive(uint64_t ctx, uint64_t type, uint64_t src, uint64_t *code);
bool vhw_append(uint64_t *dev);
bool vhw_store_device(uint64_t ctx, uint64_t type, uint64_t dev, uint64_t target);
bool vhw_error(uint64_t ctx, uint64_t reason, uint64_t code);
bool vhw_unref(uint64_t ctx);
bool vhw_free_inputs(uint64_t ctx);
bool vhw_count(uint64_t *n);
bool vhw_entry(uint64_t i, uint64_t *dev, uint64_t *type);
bool vhw_same_name(uint64_t dev, uint64_t name, uint64_t *matches);
bool vhw_grow(uint64_t *code);
bool vhw_clear_count(void);
bool vhw_new_entry(uint64_t *dev);
bool vhw_retain_entry(void);
bool vhw_name_storage(uint64_t type, uint64_t *name, uint64_t *digits);
bool vhw_format_name(uint64_t type, uint64_t name, uint64_t digits, uint64_t index);
bool vhw_by_name(uint64_t name, uint64_t *dev);
bool vhw_release_name(uint64_t name);
bool vhw_explicit_filter(uint64_t *dev);
bool vhw_device_ref(uint64_t dev, uint64_t *ref);
bool vhw_warn_filter(uint64_t n, uint64_t dev);
bool vhw_free_entry(uint64_t i);
bool vhw_free_table(void);

#endif
