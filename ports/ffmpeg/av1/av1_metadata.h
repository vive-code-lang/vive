/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_METADATA_H
#define VIVE_AV1_METADATA_H
#include <stdbool.h>
#include <stdint.h>

bool vive_av1_parser_read(uint64_t, uint64_t, uint64_t);
bool ff_vive_av1p_extra(uint64_t, uint64_t *);
bool ff_vive_av1p_reset(uint64_t);
bool ff_vive_av1p_read(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1p_log(uint64_t, uint64_t);
bool ff_vive_av1p_unit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1p_frame(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1p_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_av1p_color(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1p_sequence(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1p_timing(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1p_rate(uint64_t, uint64_t, uint64_t);
bool vive_av1_split_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_packet_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_packet_extract(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_av1_packet_payload(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_av1_packet_skipped(uint64_t, uint64_t);
bool ff_vive_av1_packet_count(uint64_t, uint64_t);
#endif
