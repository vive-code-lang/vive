/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_URL_GATEWAY_H
#define FFMPEG_VIVE_URL_GATEWAY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_url_gateway_plan(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_url_gateway_render(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint8_t *, size_t);
bool ff_vive_gateway_env(uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vive_gateway_file_close(uint64_t);
bool ff_vive_gateway_file_open(uint64_t, const uint8_t *, size_t);
bool ff_vive_gateway_file_read(uint64_t, uint8_t *, size_t, uint64_t *);
bool ff_vive_gateway_notice(uint64_t, uint64_t);
bool ff_vive_gateway_stat(const uint8_t *, size_t);
#endif
