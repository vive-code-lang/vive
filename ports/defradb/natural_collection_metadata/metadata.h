// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_NATURAL_COLLECTION_METADATA_H
#define VIVE_DEFRADB_NATURAL_COLLECTION_METADATA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum catalog_lookup { CATALOG_ALL, CATALOG_NAME, CATALOG_VERSION, CATALOG_COLLECTION };
bool vive_catalog_lookup_kind(uint64_t has_name, uint64_t has_version, uint64_t has_collection,
                              uint64_t get_inactive, uint64_t *kind);
bool vive_catalog_version_missing(const uint8_t *id, size_t id_len, uint8_t *out,
                                  size_t capacity, uint64_t *written);

enum {
    NATURAL_COLLECTION_METADATA_BYTES = 2048,
    NATURAL_COLLECTION_METADATA_WORK = 1618
};

bool vive_natural_collection_metadata(const uint8_t *sdl, size_t sdl_len,
                                      const uint8_t *selector, size_t selector_len,
                                      uint64_t has_name, uint8_t *json, size_t json_cap,
                                      uint8_t *work, size_t work_cap,
                                      uint64_t *status, uint64_t *written);

bool vive_natural_collection_duplicate(const uint8_t *sdl, size_t sdl_len,
                                       uint8_t *json, size_t json_cap, uint8_t *work,
                                       size_t work_cap, uint64_t *status, uint64_t *written);
/* Select field 0 or 1 of the declaration at start. A user type identifier
   yields its absolute span and the stock unknown-type entity. The caller
   resolves same-document and stored collection names before using it.
   Predefined types, invalid declarations and absent fields return false. */
bool vive_natural_collection_unknown_type(const uint8_t *text, size_t size,
                                          uint64_t start, uint64_t field,
                                          uint8_t *json, size_t json_cap,
                                          uint64_t *field_at, uint64_t *field_len,
                                          uint64_t *kind_at, uint64_t *kind_len,
                                          uint64_t *status, uint64_t *written);
bool vive_natural_collection_name_conflict(const uint8_t *name, size_t name_len,
                                           uint8_t *json, size_t json_cap,
                                           uint64_t *status, uint64_t *written);
/* Append a generated JSON error entity to previous output. used is zero for
   the first message. A Go newline between messages is escaped inside JSON. */
bool vive_natural_collection_error_append(const uint8_t *entity, size_t entity_len,
                                          uint8_t *out, size_t cap,
                                          uint64_t used, uint64_t *written);
bool vive_natural_collection_invalid(uint8_t *json, size_t json_cap,
                                     uint64_t *status, uint64_t *written);
bool vive_natural_collection_list_start(uint8_t *json, size_t json_cap, uint64_t *written);
bool vive_natural_collection_list_append(const uint8_t *singleton, size_t singleton_len,
                                         uint8_t *json, size_t json_cap,
                                         uint64_t used, uint64_t *written);

#endif
