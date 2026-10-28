#ifndef VIVE_DEFRADB_CID_FRAME_H
#define VIVE_DEFRADB_CID_FRAME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { VIVE_CID_MAX_DIGEST = 64, VIVE_CID_MAX_FRAME = 86 };

bool vive_cid_frame(uint64_t version, uint64_t codec, uint64_t hash_code,
                    const uint8_t *digest, size_t digest_len,
                    uint8_t *output, size_t output_len, uint64_t *written);

#endif
