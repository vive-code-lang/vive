/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_ENCODE_EXPORTS_H
#define VIVE_WV_ENCODE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_wv_encode_words(uint8_t *, size_t, uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_copy_saved_samples(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_wv_save_originals(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_original_resize(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wv_original_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_original_keep(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_original_free(uint64_t);
bool vive_wv_scan_integer(uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_fill_input(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_wv_pack_extra_integer(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_scan_float(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_pack_extra_float(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_encoder_profile(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_encoder_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_wv_encoder_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_frame_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_slot_resize(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wv_slot_install(uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_joint_transform(uint64_t, uint64_t);
bool vive_wv_joint_samples(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                           uint8_t *, size_t, uint64_t, uint64_t);
bool vive_wv_prepare_joint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_packet_allocate(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wv_frame_input(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_encode_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wv_packet_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_packet_discard(uint64_t);
bool vive_wv_block_preamble(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_block_extra_info(uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_prime_words(const uint8_t *, uint64_t, uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wv_pool_slot(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wv_slot_take(uint64_t, uint64_t *, uint64_t *);
bool vive_wv_term_planes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_search_planes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_close_work_planes(uint64_t);
bool vive_wv_term_weights(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_entropy_record(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_history_record(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_search_score(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
