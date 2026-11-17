/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CBS_AV1_WRITER_API_H
#define VIVE_CBS_AV1_WRITER_API_H
#include "cbs_instance.h"

bool VIVE_CBS_ROOT(av1_write_unit)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_assemble)(uint64_t, uint64_t, uint64_t *);
bool VIVE_CBS_ROOT(av1_place_payload)(uint8_t *, size_t, const uint8_t *, size_t,
                                      uint64_t, uint64_t, uint64_t, uint64_t);
#define CBS_AV1_WRITE_BEGIN         VIVE_CBS_HOST(av1_write_begin)
#define CBS_AV1_RESERVE_SIZE        VIVE_CBS_HOST(av1_reserve_size)
#define CBS_AV1_EMIT_SYNTAX         VIVE_CBS_HOST(av1_emit_syntax)
#define CBS_AV1_WRITE_KEEP_SEQUENCE VIVE_CBS_HOST(av1_write_keep_sequence)
#define CBS_AV1_WRITTEN_BITS        VIVE_CBS_HOST(av1_written_bits)
#define CBS_AV1_WRITE_TRAILING      VIVE_CBS_HOST(av1_write_trailing)
#define CBS_AV1_TILE_BYTES          VIVE_CBS_HOST(av1_tile_bytes)
#define CBS_AV1_WRITE_SIZE          VIVE_CBS_HOST(av1_write_size)
#define CBS_AV1_PAYLOAD_SPACE       VIVE_CBS_HOST(av1_payload_space)
#define CBS_AV1_INSTALL_PAYLOAD     VIVE_CBS_HOST(av1_install_payload)
#define CBS_AV1_WRITE_ROLLBACK      VIVE_CBS_HOST(av1_write_rollback)
#define CBS_AV1_UNIT_BYTES          VIVE_CBS_HOST(av1_unit_bytes)
#define CBS_AV1_ALLOC_FRAGMENT      VIVE_CBS_HOST(av1_alloc_fragment)
#define CBS_AV1_COPY_UNIT           VIVE_CBS_HOST(av1_copy_unit)
#define CBS_AV1_PUBLISH_FRAGMENT    VIVE_CBS_HOST(av1_publish_fragment)

bool CBS_AV1_WRITE_BEGIN(uint64_t, uint64_t *);
bool CBS_AV1_RESERVE_SIZE(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_EMIT_SYNTAX(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_WRITE_KEEP_SEQUENCE(uint64_t, uint64_t *);
bool CBS_AV1_WRITTEN_BITS(uint64_t, uint64_t *);
bool CBS_AV1_WRITE_TRAILING(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_TILE_BYTES(uint64_t, uint64_t *);
bool CBS_AV1_WRITE_SIZE(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_PAYLOAD_SPACE(uint64_t, uint64_t *, uint64_t *);
bool CBS_AV1_INSTALL_PAYLOAD(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool CBS_AV1_WRITE_ROLLBACK(uint64_t);
bool CBS_AV1_UNIT_BYTES(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_ALLOC_FRAGMENT(uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_COPY_UNIT(uint64_t, uint64_t, uint64_t, uint64_t *);
bool CBS_AV1_PUBLISH_FRAGMENT(uint64_t, uint64_t);
#endif
