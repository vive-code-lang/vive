// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_GENESIS_BLOCK_H
#define VIVE_DEFRADB_GENESIS_BLOCK_H

#include "../genesis_identity/genesis_identity.h"

enum vive_genesis_field_kind {
    VIVE_GENESIS_STRING = 0,
    VIVE_GENESIS_INT = 1,
    VIVE_GENESIS_COUNTER = 2,
};

#define VIVE_DOCUMENT_WORK_BYTES 208
#define VIVE_DOCUMENT_FIRST_CID 136
#define VIVE_DOCUMENT_SECOND_CID 172

bool vive_document_genesis(
    const uint8_t *version, size_t version_len, uint64_t count,
    const uint8_t *name_a, size_t name_a_len, uint64_t kind_a, uint64_t number_a,
    const uint8_t *text_a, size_t text_a_len,
    const uint8_t *name_b, size_t name_b_len, uint64_t kind_b, uint64_t number_b,
    const uint8_t *text_b, size_t text_b_len,
    uint8_t *data, size_t data_cap, uint8_t *field_a, size_t field_a_cap,
    uint8_t *field_b, size_t field_b_cap, uint8_t *parent, size_t parent_cap,
    uint8_t *work, size_t work_cap, uint8_t *identity, size_t identity_cap,
    uint64_t *a_size, uint64_t *b_size, uint64_t *parent_size);

bool vive_document_update(
    const uint8_t *version, size_t version_len,
    const uint8_t *name, size_t name_len, uint64_t kind, uint64_t number,
    const uint8_t *text, size_t text_len,
    const uint8_t *old_field, size_t old_field_len, uint64_t field_priority,
    const uint8_t *old_parent, size_t old_parent_len, uint64_t document_priority,
    uint8_t *data, size_t data_cap, uint8_t *field, size_t field_cap,
    uint8_t *parent, size_t parent_cap, uint8_t *work, size_t work_cap,
    uint64_t *field_size, uint64_t *parent_size);

bool vive_document_delete(
    const uint8_t *version, size_t version_len, const uint8_t *heads, size_t heads_len,
    uint64_t max_priority, uint8_t *parent, size_t parent_cap, uint8_t *work, size_t work_cap,
    uint8_t *frame, size_t frame_cap, uint64_t *parent_size);

bool vive_document_counter_increment(
    const uint8_t *version, size_t version_len, const uint8_t *name, size_t name_len,
    uint64_t increment, uint64_t nonce,
    const uint8_t *old_field, size_t old_field_len, uint64_t field_priority,
    const uint8_t *old_parent, size_t old_parent_len, uint64_t document_priority,
    uint8_t *field, size_t field_cap, uint8_t *parent, size_t parent_cap,
    uint8_t *work, size_t work_cap, uint64_t *field_size, uint64_t *parent_size);

#endif
