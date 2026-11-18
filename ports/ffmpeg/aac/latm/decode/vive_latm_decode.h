/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LATM_DECODE_H
#define VIVE_LATM_DECODE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_latmd_transport(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_latmd_prefix(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_latmd_position(uint64_t, uint64_t *);
bool ff_latmd_parse_asc(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_latmd_config(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_latmd_frame_state(uint64_t, uint64_t *, uint64_t *);
bool ff_latmd_message(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_latmd_reset(uint64_t);
bool ff_latmd_capacity(uint64_t, uint64_t *);
bool ff_latmd_reserve(uint64_t, uint64_t);
bool ff_latmd_begin_copy(uint64_t, uint64_t);
bool ff_latmd_copy_octet(uint64_t, uint64_t);
bool ff_latmd_pad(uint64_t, uint64_t);
bool ff_latmd_advance(uint64_t, uint64_t);
bool ff_latmd_finish(uint64_t, uint64_t, uint64_t, uint64_t);
#endif
