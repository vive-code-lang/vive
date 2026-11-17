/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_METADATA_ABI_H
#define VIVE_FORMAT_METADATA_ABI_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_format_metadata_context(uint64_t, uint64_t, uint64_t);
bool vive_format_metadata_convert(uint64_t, uint64_t, uint64_t);
bool vive_format_metadata_equal(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

bool ff_vive_md_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_md_counts(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_md_field(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_md_match(uint64_t, uint64_t, uint64_t *);
bool ff_vive_md_next(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_md_publish(uint64_t, uint64_t);
bool ff_vive_md_row(uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
