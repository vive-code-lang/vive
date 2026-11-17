/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_BSF_TRUEHD_H
#define VIVE_BSF_TRUEHD_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_bsf_truehd_filter(uint64_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint64_t, uint64_t);
bool vive_bsf_truehd_checksum(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_bsf_truehd_copy(const uint8_t *, size_t, uint8_t *, size_t);
const uint32_t *ff_vive_truehd_crc_table(void);
bool ff_vive_truehd_store_streams(uint64_t, uint64_t);
bool ff_vive_truehd_major_error(uint64_t, uint64_t);
bool ff_vive_truehd_writable(uint64_t, uint64_t, uint64_t);
bool ff_vive_truehd_publish(uint64_t, uint64_t);
#endif
