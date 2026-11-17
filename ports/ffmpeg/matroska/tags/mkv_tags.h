/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_TAGS_H
#define VIVE_MKV_TAGS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mkv_tags_targets(uint64_t, uint64_t, uint64_t);
bool vive_mkv_tags_visit(uint64_t, uint64_t);
bool vive_mkv_tags_key(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mkv_tags_suffix(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_mkv_tags_language(const uint8_t *, size_t, uint64_t *);

bool ff_vive_mkv_tag_apply(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_tag_assign(uint64_t, uint64_t);
bool ff_vive_mkv_tag_candidate(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_tag_candidates(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_tag_convert(uint64_t);
bool ff_vive_mkv_tag_descend(uint64_t, uint64_t);
bool ff_vive_mkv_tag_format(uint64_t, uint64_t);
bool ff_vive_mkv_tag_group(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_tag_item(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_tag_language(uint64_t, uint64_t *);
bool ff_vive_mkv_tag_missing(uint64_t);
bool ff_vive_mkv_tag_missing_target(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_tag_suffix(uint64_t, uint64_t);
#endif
