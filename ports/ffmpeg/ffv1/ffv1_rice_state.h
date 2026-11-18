/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFV1_RICE_STATE_H
#define VIVE_FFV1_RICE_STATE_H
#include "ffv1_rice_vive.h"

/* GetBitContext includes AVPacket's accessible input padding. Its logical
 * cursor either clamps eight bits past the stream or advances unchecked. */
#define VIVE_FFV1_INDEX_LIMIT(gb) (UNCHECKED_BITSTREAM_READER ? UINT64_MAX : (uint64_t)(gb)->size_in_bits + 8)

/* Serialize the fields rather than assuming the host VlcState's byte order. */
static inline uint64_t vive_ffv1_pack_state(const VlcState *s)
{
    return s->error_sum | (uint64_t)(uint16_t)s->drift << 32 |
           (uint64_t)(uint8_t)s->bias << 48 | (uint64_t)s->count << 56;
}

static inline void vive_ffv1_unpack_state(VlcState *s, uint64_t packed)
{
    s->error_sum = (uint32_t)packed;
    s->drift = (int)((packed >> 32) & 65535) - (int)((packed >> 47) & 1) * 65536;
    s->bias = (int)((packed >> 48) & 255) - (int)((packed >> 55) & 1) * 256;
    s->count = packed >> 56;
}
#endif
