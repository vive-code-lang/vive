/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AIFF_METADATA_H
#define VIVE_AIFF_METADATA_H

#include <stdbool.h>
#include <stdint.h>

bool vive_aiff_metadata_fields(uint64_t which, uint64_t length, uint64_t *tag, uint64_t *stored);
bool vive_aiff_write_metadata(uint64_t format, uint64_t count);
bool ff_vive_aiff_lookup(uint64_t format, uint64_t which, uint64_t *value, uint64_t *length);
bool ff_vive_aiff_write_chunk(uint64_t format, uint64_t tag, uint64_t value, uint64_t stored);

#endif
