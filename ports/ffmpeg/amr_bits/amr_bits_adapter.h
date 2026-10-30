/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AMR_BITS_LOCAL
#include VIVE_AMR_BITS_LOCAL
#else
#include <vive_amr_bits.h>
#endif

static inline bool ff_vive_amr_unpack(void *frame, size_t frame_bytes, const uint8_t *payload,
                                      size_t payload_bytes, ViveAMRBitMap table)
{
    return vive_amr_unpack(payload, payload_bytes, table.data,
                           table.bytes, frame, frame_bytes, sizeof(R_TABLE_TYPE), HAVE_BIGENDIAN);
}
