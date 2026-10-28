#ifndef VIVE_DEFRADB_NATURAL_JSON_SYNTAX_ERROR_H
#define VIVE_DEFRADB_NATURAL_JSON_SYNTAX_ERROR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { NATURAL_JSON_SYNTAX_ENTITY_MAX = 16384 };

/* Bounded REST input. On success the entity includes its trailing newline. */
bool vive_natural_json_syntax_error(const uint8_t *src, size_t len,
                                    uint8_t *work, size_t cap,
                                    uint8_t *out, size_t out_cap,
                                    uint64_t *written);

#endif
