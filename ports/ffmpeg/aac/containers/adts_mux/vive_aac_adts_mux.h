/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_ADTS_MUX_H
#define VIVE_AAC_ADTS_MUX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_adts_mux_init(uint64_t, const uint8_t *, size_t, uint8_t *, size_t);
bool vive_adts_mux_packet(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t,
                          uint8_t *, size_t, uint8_t *, size_t);
bool vive_adts_mux_tags(uint64_t, uint64_t, uint64_t);
bool vive_adts_mux_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_admux_fields(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_admux_enable(uint64_t);
bool ff_admux_queue(uint64_t, uint64_t);
bool ff_admux_store(uint64_t);
bool ff_admux_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_admux_header(uint64_t);
bool ff_admux_pce(uint64_t, uint64_t);
bool ff_admux_packet(uint64_t);
bool ff_admux_id3(uint64_t);
bool ff_admux_ape(uint64_t);
bool ff_admux_error(uint64_t, uint64_t, uint64_t);
#endif
