/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP9_RECON_H
#define VIVE_VP9_RECON_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_vp9_neighbor_sources(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                               uint64_t *);
bool vive_vp9_prepare_edges(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *result);
bool vive_vp9_reference_region(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_vp9_recon_transform_plane(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                                    size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t);
bool ff_vive_vp9_predict_intra(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vp9_inverse_block(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t);
bool vive_vp9_recon_predict(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t *result);
bool ff_vive_vp9_compensate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
