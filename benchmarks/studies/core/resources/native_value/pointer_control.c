// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Compile the emitted value body in this translation unit and keep the caller's seven-output ABI.
#ifdef VIVE_INLINE_BODY
#define vive_cid_parse __attribute__((always_inline)) vive_cid_parse_value
#else
#define vive_cid_parse vive_cid_parse_value
#endif
#include "vive_cid_parse.c"
#undef vive_cid_parse

bool vive_cid_parse(const uint8_t *data, size_t length, uint64_t *status, uint64_t *version,
                    uint64_t *codec, uint64_t *hash, uint64_t *offset, uint64_t *size,
                    uint64_t *consumed)
{
    struct vive_cid_parse_result value = vive_cid_parse_value(data, length);
    if (!value.ok)
        return false;
    *status = value.out_status;
    *version = value.out_version;
    *codec = value.out_codec;
    *hash = value.out_hash;
    *offset = value.out_offset;
    *size = value.out_length;
    *consumed = value.out_consumed;
    return true;
}
