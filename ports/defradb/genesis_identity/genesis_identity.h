#ifndef VIVE_DEFRADB_GENESIS_IDENTITY_H
#define VIVE_DEFRADB_GENESIS_IDENTITY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { VIVE_GENESIS_WORK_BYTES = 136, VIVE_GENESIS_IDENTITY_BYTES = 151 };
struct vive_genesis_result {
    uint8_t cid[36];
    uint8_t cid_text[59];
    uint8_t uuid[16];
    uint8_t docid_text[40];
};

bool vive_genesis_identity(const uint8_t *block, size_t block_len,
                           uint8_t *work, size_t work_len,
                           uint8_t *output, size_t output_len);

#endif
