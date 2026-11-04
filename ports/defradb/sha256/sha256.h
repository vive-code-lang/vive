#ifndef VIVE_DEFRADB_SHA256_H
#define VIVE_DEFRADB_SHA256_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { VIVE_SHA256_CONTEXT_BYTES = 104, VIVE_SHA256_DIGEST_BYTES = 32 };

bool vive_sha256_start(uint8_t *context, size_t context_len);
bool vive_sha256_update(uint8_t *context, size_t context_len, const uint8_t *input, size_t input_len);
bool vive_sha256_final(uint8_t *context, size_t context_len, uint8_t *digest, size_t digest_len);

/* Link the optional native Core exports and compression provider to use these entries. */
bool vive_sha256_update_native(uint8_t *context, size_t context_len, const uint8_t *input, size_t input_len);
bool vive_sha256_final_native(uint8_t *context, size_t context_len, uint8_t *digest, size_t digest_len);

#endif
