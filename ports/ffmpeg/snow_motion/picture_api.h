/* SPDX-License-Identifier: LGPL-2.1-or-later */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vsdp_blend(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_export(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_key_row(uint64_t, uint64_t, uint64_t, uint64_t);
bool vsdp_node(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vsdp_predict(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_predict_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_predict_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_snow_key_line(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
#endif
