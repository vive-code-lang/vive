#ifndef VIVE_DEFRADB_SHA1_H
#define VIVE_DEFRADB_SHA1_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { VIVE_SHA1_CONTEXT_BYTES = 92, VIVE_SHA1_DIGEST_BYTES = 20 };

bool vive_sha1_start(uint8_t *context, size_t context_len);
bool vive_sha1_update(uint8_t *context, size_t context_len, const uint8_t *input, size_t input_len);
bool vive_sha1_final(uint8_t *context, size_t context_len, uint8_t *digest, size_t digest_len);

#endif
