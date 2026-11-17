/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_MJPEG_PACKET_H
#define VIVE_FFMPEG_MJPEG_PACKET_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_packet_reset_headers(uint64_t, uint64_t);
bool ff_vive_packet_release_icc(uint64_t);
bool ff_vive_packet_free_chunk(uint64_t, uint64_t);
bool ff_vive_packet_clear_chunks(uint64_t, uint64_t);
bool ff_vive_packet_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_packet_bind_marker(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_packet_used(uint64_t, uint64_t *);
bool ff_vive_packet_skip_all(uint64_t, uint64_t *);
bool ff_vive_packet_explode(uint64_t, uint64_t *);
bool ff_vive_packet_app(uint64_t, uint64_t, uint64_t *);
bool ff_vive_packet_comment(uint64_t, uint64_t *);
bool ff_vive_packet_quant(uint64_t, uint64_t *);
bool ff_vive_packet_huffman(uint64_t, uint64_t *);
bool ff_vive_packet_restart(uint64_t, uint64_t *);
bool ff_vive_packet_start_image(uint64_t, uint64_t, uint64_t);
bool ff_vive_packet_start_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_packet_extension(uint64_t, uint64_t *);
bool ff_vive_packet_start_scan(uint64_t, uint64_t *);
bool ff_vive_packet_picture(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_packet_reconstruct(uint64_t);
bool ff_vive_packet_reset_scans(uint64_t);
bool ff_vive_packet_set_bottom(uint64_t, uint64_t);
bool ff_vive_packet_finish_hw(uint64_t, uint64_t *);
bool ff_vive_packet_ref_frame(uint64_t, uint64_t *);
bool ff_vive_packet_deliver(uint64_t, uint64_t);
bool ff_vive_packet_clear_picture(uint64_t);

bool vive_mjpeg_packet_profile(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mjpeg_packet_clear_icc(uint64_t, uint64_t, uint64_t);
bool vive_mjpeg_packet_read(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *);
#endif
