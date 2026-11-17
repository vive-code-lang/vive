/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_NAL_PACKET_H
#define VIVE_NAL_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_nalp_workspace(uint64_t, uint64_t);
bool ff_vive_nalp_start(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_nalp_make(uint64_t, uint64_t, uint64_t);
bool ff_vive_nalp_extract(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_nalp_bits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_nalp_reader(uint64_t, uint64_t, uint64_t *);
bool ff_vive_nalp_header(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_nalp_publish(uint64_t, uint64_t);
bool ff_vive_nalp_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_nalp_drop_positions(uint64_t, uint64_t);
bool ff_vive_nalp_drop_records(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_nalp_clear_sizes(uint64_t);
bool ff_vive_rbsp_unref(uint64_t);
bool ff_vive_rbsp_free(uint64_t);
bool ff_vive_rbsp_allocate(uint64_t, uint64_t);
bool ff_vive_rbsp_reference(uint64_t, uint64_t);
bool ff_vive_rbsp_capacity(uint64_t, uint64_t);
bool ff_vive_rbsp_zero(uint64_t, uint64_t);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_h26x_rbsp_capacity(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_h26x_rbsp_refresh(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_h26x_packet_split(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *);
bool vive_h26x_packet_close(uint64_t, uint64_t);
#endif
#endif
