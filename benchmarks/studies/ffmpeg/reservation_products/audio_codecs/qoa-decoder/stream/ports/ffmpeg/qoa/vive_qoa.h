/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QOA_H
#define VIVE_QOA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_qoa_probe(const uint8_t *, size_t);
bool vive_qoa_read_stream(uint64_t);
bool vive_qoa_read_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_qoa_decode_frame(uint64_t, const uint8_t *, size_t);
bool vive_qoa_samples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qoa_next(uint64_t, uint64_t, uint64_t *);
bool ff_vive_qoa_peek(uint64_t, uint64_t *);
bool ff_vive_qoa_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qoa_allocate(uint64_t, uint64_t);
bool ff_vive_qoa_fill(uint64_t, uint64_t);
bool ff_vive_qoa_publish_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qoa_discard_packet(uint64_t);
bool ff_vive_qoa_acquire(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qoa_reconstruct(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_qoa_publish_frame(uint64_t);
bool ff_vive_qoa_discard_frame(uint64_t);
#endif
