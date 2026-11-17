/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_RTP_H
#define VIVE_MPA_RTP_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mpa_rtp_close(uint64_t job);
bool vive_mpa_rtp_parse(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t *);

bool ff_vive_mpar_log(uint64_t job, uint64_t reason, uint64_t detail);
bool ff_vive_mpar_packet_new(uint64_t job, uint64_t size, uint64_t *ret);
bool ff_vive_mpar_packet_fill(uint64_t job, const uint8_t *src, size_t size);
bool ff_vive_mpar_packet_unref(uint64_t job);
bool ff_vive_mpar_split_alloc(uint64_t job, uint64_t size, uint64_t *ok);
bool ff_vive_mpar_split_fill(uint64_t job, const uint8_t *src, size_t size);
bool ff_vive_mpar_split_pos(uint64_t job, uint64_t pos);
bool ff_vive_mpar_split_drop(uint64_t job);
bool ff_vive_mpar_split_close(uint64_t job);
bool ff_vive_mpar_fragment_drop(uint64_t job);
bool ff_vive_mpar_clock(uint64_t job, uint64_t *timestamp);
bool ff_vive_mpar_fragment_start(uint64_t job, uint64_t size, uint64_t current,
                                 uint64_t *ret);
bool ff_vive_mpar_fragment_write(uint64_t job, const uint8_t *src, size_t size);
bool ff_vive_mpar_fragment_size(uint64_t job, uint64_t current);
bool ff_vive_mpar_finalize(uint64_t job, uint64_t *ret);
#endif
