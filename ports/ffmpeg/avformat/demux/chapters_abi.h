/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_DEMUX_CHAPTERS_ABI_H
#define VIVE_FORMAT_DEMUX_CHAPTERS_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_demux_chapters_end(uint8_t *rows, size_t bytes, uint64_t width, uint64_t big,
                             uint64_t duration, uint64_t start, uint64_t timer_units);
bool ff_vive_chapter_key(uint64_t chapter, uint64_t *id, uint64_t *start, uint64_t *num, uint64_t *den);
bool ff_vive_chapter_end(uint64_t chapter, uint64_t *end);
bool ff_vive_chapter_set_end(uint64_t chapter, uint64_t end);
#endif
