/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VC1_TEST_H
#define VIVE_VC1_TEST_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vc1_test_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vc1_test_read_header(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vc1_test_read_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vc1_test_write_header(uint64_t, const uint8_t *, size_t, uint64_t,
                                uint64_t, uint64_t, uint64_t);
bool vive_vc1_test_write_packet(uint64_t, const uint8_t *, size_t, uint64_t,
                                uint64_t, uint64_t, uint64_t *);
bool vive_vc1_test_write_trailer(uint64_t, uint64_t, uint64_t);

bool ff_vive_rcv_bytes(uint64_t, const uint8_t *, size_t);
bool ff_vive_rcv_clock(uint64_t);
bool ff_vive_rcv_dimension(uint64_t, uint64_t, uint64_t);
bool ff_vive_rcv_duration(uint64_t, uint64_t);
bool ff_vive_rcv_eof(uint64_t, uint64_t *);
bool ff_vive_rcv_extra(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rcv_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rcv_packet_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_rcv_position(uint64_t, uint64_t, uint64_t);
bool ff_vive_rcv_pts(uint64_t, uint64_t);
bool ff_vive_rcv_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_rcv_seek(uint64_t);
bool ff_vive_rcv_skip(uint64_t, uint64_t);
bool ff_vive_rcv_stream(uint64_t, uint64_t *);
bool ff_vive_rcv_timing(uint64_t, uint64_t, uint64_t);
bool ff_vive_rcv_write(uint64_t, uint64_t, uint64_t);
bool ff_vive_rcv_zero_fps(uint64_t);
#endif
