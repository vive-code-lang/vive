/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_IVF_H
#define VIVE_IVF_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_ivf_probe(const uint8_t *, size_t, uint64_t *);
bool vive_ivf_stream_fields(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_ivf_packet_fields(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_ivf_mux_mode(uint64_t, uint64_t *);
bool vive_ivf_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *);
bool vive_ivf_write_packet(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ivf_trailer(uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
#endif
