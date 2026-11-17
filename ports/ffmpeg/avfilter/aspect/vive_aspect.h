/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ASPECT_H
#define VIVE_ASPECT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aspect_expr(const uint8_t *text, size_t len, uint64_t width, uint64_t height,
                      uint64_t sar_num, uint64_t sar_den, uint64_t chroma_w, uint64_t chroma_h,
                      uint64_t max, uint64_t *num, uint64_t *den);
bool vive_aspect_plan(uint64_t setdar, uint64_t width, uint64_t height,
                      uint64_t input_num, uint64_t input_den, uint64_t saved_num, uint64_t saved_den,
                      uint64_t num, uint64_t den, uint64_t *link_num, uint64_t *link_den,
                      uint64_t *frame_num, uint64_t *frame_den, uint64_t *old_dar_num,
                      uint64_t *old_dar_den, uint64_t *new_dar_num, uint64_t *new_dar_den);
#endif
