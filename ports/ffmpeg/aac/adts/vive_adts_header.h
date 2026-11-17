/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ADTS_HEADER_H
#define VIVE_ADTS_HEADER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_aac_adts_header(const uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_adts_frame(uint64_t, uint64_t *);
bool ff_aac_adts_parse(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_adts_multiple(uint64_t);
bool ff_aac_adts_push(uint64_t);
bool ff_aac_adts_channel(uint64_t, uint64_t);
bool ff_aac_adts_configs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_adts_layout(uint64_t, uint64_t);
bool ff_aac_adts_configure(uint64_t, uint64_t);
bool ff_aac_adts_dual_layout(uint64_t);
bool ff_aac_adts_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_adts_implicit(uint64_t);
bool ff_aac_adts_crc(uint64_t);
#endif
