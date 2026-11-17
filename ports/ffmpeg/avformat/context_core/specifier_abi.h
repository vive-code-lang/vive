/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFORMAT_SPECIFIER_ABI_H
#define VIVE_AVFORMAT_SPECIFIER_ABI_H
#include "select_abi.h"

bool vive_format_specifier_match(uint64_t ctx, uint64_t stream, const uint8_t *text,
                                 size_t length, uint64_t long_max, uint64_t invalid,
                                 uint64_t nomem, uint64_t *result);
bool ff_vive_fsp_index(uint64_t stream, uint64_t *index);
bool ff_vive_fsp_id(uint64_t stream, uint64_t *id);
bool ff_vive_fsp_type(uint64_t stream, uint64_t *media, uint64_t *disposition);
bool ff_vive_fsp_params(uint64_t stream, uint64_t *media, uint64_t *codec, uint64_t *format,
                        uint64_t *rate, uint64_t *channels, uint64_t *width, uint64_t *height);
bool ff_vive_fsp_group_count(uint64_t ctx, uint64_t *n);
bool ff_vive_fsp_group(uint64_t ctx, uint64_t index, uint64_t *handle);
bool ff_vive_fsp_group_info(uint64_t group, uint64_t *id, uint64_t *count);
bool ff_vive_fsp_group_member(uint64_t group, uint64_t index, uint64_t *member);
bool ff_vive_fsp_number_error(uint64_t error);
bool ff_vive_fsp_dup(const uint8_t *key, size_t length, uint64_t *handle);
bool ff_vive_fsp_tag(uint64_t stream, uint64_t key, uint64_t *value);
bool ff_vive_fsp_equals(uint64_t value, const uint8_t *text, size_t length, uint64_t *equal);
bool ff_vive_fsp_free(uint64_t key);
bool ff_vive_fsp_invalid(uint64_t ctx, const uint8_t *text, size_t length);
#endif
