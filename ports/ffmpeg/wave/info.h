/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVE_INFO_H
#define VIVE_WAVE_INFO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

struct WaveTags { uint8_t *wire; size_t size, capacity; bool bitexact, encoded; };
bool wave_tags_collect(struct WaveTags *tags, const uint8_t *list, size_t size, uint64_t begin, uint64_t end);
bool wave_tags_file(struct WaveTags *tags, const uint8_t *file, size_t size, uint64_t data_at, uint64_t bytes);
bool wave_tags_write(FILE *out, uint8_t *header, size_t header_size, struct WaveTags *tags);
void wave_tags_free(struct WaveTags *tags);
#endif
