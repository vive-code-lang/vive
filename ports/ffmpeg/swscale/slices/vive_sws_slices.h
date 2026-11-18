/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_SLICES_H
#define VIVE_SWS_SLICES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_rotate_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_bind_window(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_sws_ring_capacity(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_sws_neutral_line(uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_table_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_table_new(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_storage_begin(uint64_t, uint64_t);
bool ff_vive_sws_slice_info(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_sws_line_count(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_new_block(uint64_t, uint64_t *);
bool ff_vive_sws_put_pointer(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_free_pointer(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_clear_table(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_storage_disown(uint64_t);
bool ff_vive_sws_free_table(uint64_t, uint64_t);
bool vive_sws_build_chain(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *);
bool vive_sws_release_chain(uint64_t);
bool ff_vive_sws_geometry(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                          uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_describe(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_half_table(uint64_t, uint64_t *);
bool ff_vive_sws_new_descriptors(uint64_t, uint64_t *);
bool ff_vive_sws_new_slices(uint64_t, uint64_t *);
bool ff_vive_sws_slice_at(uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_neutral(uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_gamma_stage(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_luma_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_luma_scale(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_chroma_format(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_chroma_scale(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_vertical_scale(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_collections(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_sws_release_instance(uint64_t, uint64_t);
bool ff_vive_sws_release_descriptors(uint64_t);
bool ff_vive_sws_release_slices(uint64_t);
bool ff_vive_sws_release_half_table(uint64_t);
#endif
