/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MXF_ESSENCE_H
#define VIVE_MXF_ESSENCE_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mxf_eia608_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mxf_aes3_unpack(uint8_t *p0, size_t n0, uint64_t x1, uint64_t x2, uint64_t *result);
bool vive_mxf_aes3_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_mxf_encrypted_triplet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t *result);
#endif
bool ff_vive_mxf_essence_aes_init(uint64_t, uint64_t *);
bool ff_vive_mxf_essence_ber(uint64_t, uint64_t *);
bool ff_vive_mxf_essence_check_block(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mxf_essence_check_read(uint64_t, uint64_t *);
bool ff_vive_mxf_essence_decrypt(uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_essence_index(uint64_t, uint64_t *);
bool ff_vive_mxf_essence_issue(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mxf_essence_iv(uint64_t);
bool ff_vive_mxf_essence_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_essence_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mxf_essence_shrink(uint64_t, uint64_t);
bool ff_vive_mxf_essence_skip(uint64_t, uint64_t);
bool ff_vive_mxf_essence_source_key(uint64_t, uint64_t *);
bool ff_vive_mxf_essence_stream(uint64_t, uint64_t);
bool ff_vive_mxf_essence_tell(uint64_t, uint64_t *);
bool ff_vive_mxf_unpack_aes3(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
