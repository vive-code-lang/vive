/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VPX_ENCODE_FRAMES_H
#define VIVE_VPX_ENCODE_FRAMES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_vpx_neutral_chroma(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_vpx_alpha_payload(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vpx_copy_payload(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_vpx_accumulate_error(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_vpx_packet_flags(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                           uint64_t *);
bool vive_vpx_move_sse(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *,
                       uint64_t *);
bool vive_vpx_unsigned_option(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_vpx_layer_plan(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_vpx_frame_duration(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_vpx_alpha_needed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vpx_encode_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *);
bool vive_vpx_image_metadata(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t *, uint64_t *);
bool vive_vpx_may_drop(uint64_t, uint64_t, uint64_t *);
bool vive_vpx_metadata_submit(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t *);
bool vive_vpx_metadata_apply(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vpx_metadata_clear(uint64_t);
bool vive_vpx_frame_list_clear(uint64_t);
bool vive_vpx_drain_packets(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *);
bool vive_vpx_append_frame(uint64_t, uint64_t, uint64_t *);
bool vive_vpx_store_frame(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_vpx_roi_segments(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_vpx_roi_paint(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                        uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_vpx_roi_policy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vpx_roi_geometry(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vpx_reconfigure(uint64_t, uint64_t *);
bool ff_vive_vpx_image(uint64_t, uint64_t *);
bool ff_vive_vpx_alpha_image(uint64_t, uint64_t *);
bool ff_vive_vpx_frame_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpx_ref_config(uint64_t, uint64_t *);
bool ff_vive_vpx_roi(uint64_t);
bool ff_vive_vpx_remember(uint64_t, uint64_t *);
bool ff_vive_vpx_set_layers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_duration(uint64_t, uint64_t *);
bool ff_vive_vpx_encode(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_drain(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_paired(uint64_t, uint64_t *);
bool ff_vive_vpx_paired_output(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_stats_output(uint64_t, uint64_t *);
bool ff_vive_vpx_advance(uint64_t);
bool ff_vive_vpx_hold_hdr(uint64_t, uint64_t *);
bool ff_vive_vpx_hold_opaque(uint64_t, uint64_t *);
bool ff_vive_vpx_metadata_put(uint64_t, uint64_t *);
bool ff_vive_vpx_metadata_evict(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_metadata_release(uint64_t);
bool ff_vive_vpx_metadata_peek(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vpx_metadata_attach(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_metadata_discard(uint64_t, uint64_t);
bool ff_vive_vpx_free_fifo(uint64_t);
bool ff_vive_vpx_list_next(uint64_t, uint64_t *);
bool ff_vive_vpx_free_node(uint64_t);
bool ff_vive_vpx_queue_front(uint64_t, uint64_t *);
bool ff_vive_vpx_queue_pop(uint64_t);
bool ff_vive_vpx_sdk_packet(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_vpx_direct_packet(uint64_t, uint64_t *);
bool ff_vive_vpx_retain_packet(uint64_t, uint64_t *);
bool ff_vive_vpx_save_statistics(uint64_t, uint64_t *);
bool ff_vive_vpx_save_psnr(uint64_t);
bool ff_vive_vpx_link_next(uint64_t, uint64_t *);
bool ff_vive_vpx_link_frame(uint64_t, uint64_t, uint64_t *);
bool ff_vive_vpx_output_buffer(uint64_t, uint64_t *);
bool ff_vive_vpx_output_data(uint64_t);
bool ff_vive_vpx_output_stats(uint64_t, uint64_t);
bool ff_vive_vpx_output_alpha(uint64_t, uint64_t *);
bool ff_vive_vpx_output_finish(uint64_t, uint64_t *, uint64_t *);
#endif
