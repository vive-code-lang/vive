/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_DECODER_PACKET_H
#define VIVE_AVC_DECODER_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vdcd_start(uint64_t, uint64_t, uint64_t);
bool vdcd_release_ec(uint64_t);
bool vdcd_side(uint64_t, uint64_t *, uint64_t *);
bool vdcd_extra(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vdcd_is_avc(uint64_t, uint64_t *);
bool vdcd_read_nals(uint64_t, uint64_t *);
bool vdcd_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vdcd_field_end(uint64_t, uint64_t *);
bool vdcd_output(uint64_t, uint64_t *);
bool vdcd_finish(uint64_t, uint64_t, uint64_t *);
bool vdcd_drain(uint64_t, uint64_t, uint64_t *);
bool vdcd_no_frame(uint64_t);
bool vdcd_output_valid(uint64_t);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_decode_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
#endif
