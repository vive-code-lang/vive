/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_H
#define VIVE_PRORES_KS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "rate_api.h"
#include "ks_config_api.h"

bool vive_prores_ks_coefficients(const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_prores_ks_alpha_plane(const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_ks_alpha_rows(const uint8_t *, size_t, uint8_t *, size_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_prores_ks_frame_header(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_ks_picture_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_ks_slice_prefix(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_ks_slice_fields(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_prores_ks_span_size(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_ks_scale_matrix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_ks_plane_geometry(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                   uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                                   uint64_t *, uint64_t *, uint64_t *);
bool vive_prores_ks_encode_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_ks_allocate_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_start_frame(uint64_t, uint64_t *);
bool ff_vive_ks_start_picture(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_quantize(uint64_t, uint64_t *);
bool ff_vive_ks_read_quant(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_start_slice(uint64_t, uint64_t, uint64_t);
bool ff_vive_ks_use_quant(uint64_t, uint64_t);
bool ff_vive_ks_grow_packet(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_send_color(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_send_alpha(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_end_slice(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t);
bool ff_vive_ks_backfill(uint64_t, uint64_t, uint64_t);
bool ff_vive_ks_publish(uint64_t, uint64_t, uint64_t);
bool vive_prores_ks_seed_nodes(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_prores_ks_init_workers(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prores_ks_close_workers(uint64_t, uint64_t);
bool ff_vive_ks_reserve_slices(uint64_t, uint64_t *);
bool ff_vive_ks_reserve_threads(uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_reserve_nodes(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_ks_has_workers(uint64_t, uint64_t *);
bool ff_vive_ks_release_nodes(uint64_t, uint64_t);
bool ff_vive_ks_release_workers(uint64_t);
#endif
