/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_LTP_H
#define VIVE_AAC_LTP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_aac_syntax_bits(uint64_t reader, uint64_t width, uint64_t *value);
bool vive_aac_ltp_read(uint64_t reader, uint64_t bands, uint64_t precision, uint8_t *used,
                       size_t count, uint64_t *lag, uint64_t *coefficient);
typedef bool ViveLTPChannel(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef bool ViveLTPUpdate(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, const uint8_t *, size_t, uint64_t,
                           uint8_t *, size_t, uint8_t *, size_t, uint64_t);
extern ViveLTPChannel vive_aac_ltp_channel, vive_aac_ltp_channel_fixed;
extern ViveLTPUpdate vive_aac_ltp_update, vive_aac_ltp_update_fixed;
bool ff_aac_float_ltp_transform(uint64_t, uint8_t *, size_t, const uint8_t *, size_t);
bool ff_aac_float_ltp_shape(uint64_t, uint8_t *, size_t);
bool ff_aac_fixed_ltp_transform(uint64_t, uint8_t *, size_t, const uint8_t *, size_t);
bool ff_aac_fixed_ltp_shape(uint64_t, uint8_t *, size_t);
#endif
