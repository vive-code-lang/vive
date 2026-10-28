#ifndef VIVE_DEFRADB_CID_PARSE_H
#define VIVE_DEFRADB_CID_PARSE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum vive_cid_parse_status {
    VIVE_CID_PARSE_OK = 0,
    VIVE_CID_PARSE_VARINT_EOF = 1,
    VIVE_CID_PARSE_VARINT_ERROR = 2,
    VIVE_CID_PARSE_INVALID_VERSION = 3,
    VIVE_CID_PARSE_EXPLICIT_V0 = 4,
    VIVE_CID_PARSE_MULTIHASH_ERROR = 5,
    VIVE_CID_PARSE_V0_DIGEST_EOF = 6
};

bool vive_cid_parse(const uint8_t *input, size_t input_len,
                    uint64_t *status, uint64_t *version, uint64_t *codec,
                    uint64_t *hash, uint64_t *digest_offset,
                    uint64_t *digest_length, uint64_t *consumed);

#endif
