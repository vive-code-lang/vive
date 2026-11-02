/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_FRAME_H
#define VIVE_MKV_FRAME_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_frame_buffer(uint64_t block, uint64_t data, uint64_t size, uint64_t padding, uint64_t emit,
                           uint64_t *ref);
bool vmkf_share(uint64_t block, uint64_t *ref);
bool vmkf_adopt(uint64_t data, uint64_t span, uint64_t *ref);
bool vmkf_free(uint64_t data);
#endif
