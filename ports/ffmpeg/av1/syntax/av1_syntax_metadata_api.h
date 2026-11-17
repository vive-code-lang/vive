/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_SYNTAX_METADATA_API_H
#define VIVE_AV1_SYNTAX_METADATA_API_H
#include "cbs_instance.h"
#define AV1_META_SEQUENCE VIVE_CBS_HOST(av1_meta_sequence)
#define AV1_META_STORAGE VIVE_CBS_HOST(av1_meta_storage)
bool AV1_META_SEQUENCE(uint64_t, uint64_t *, uint64_t *);
bool AV1_META_STORAGE(uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_syntax_tile_list)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_metadata_kind)(uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_syntax_hdr_cll)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_hdr_mdcv)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_scalability)(uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_syntax_scalability_structure)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_t35)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_timecode)(uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_byte_payload)(uint64_t, uint64_t);
bool VIVE_CBS_ROOT(av1_syntax_payload_extent)(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#endif
