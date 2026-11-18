/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AAC_SBR_H
#define VIVE_FFMPEG_AAC_SBR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include "vive_aac_sbr_numerics.h"
#include "vive_aac_ps_reconstruction.h"
#include "vive_aac_sbrdsp.h"

bool vive_aac_sbr_header(const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_ps_read(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_install_books(uint64_t, const uint8_t *, size_t, uint64_t);
bool vive_aac_sbr_extension_float(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_extension_fixed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_usac(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_grid(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_copy_grid(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                            const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_deltas(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_inverse(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_levels(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_master(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_derived(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aac_sbr_patches(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_limiter(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_lowband(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_planes(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                         size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_highband_float(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_highband_fixed(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aac_sbr_qmf_analysis_float(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                  uint64_t);
bool vive_aac_sbr_qmf_analysis_fixed(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                  uint64_t);
bool vive_aac_sbr_qmf_synthesis_float(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                  uint64_t);
bool vive_aac_sbr_qmf_synthesis_fixed(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                                  uint64_t);
bool vive_aac_sbr_map(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                      size_t, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_estimate_float(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_estimate_fixed(uint64_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                                 const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_sbr_turnoff_float(uint64_t);
bool vive_aac_sbr_turnoff_fixed(uint64_t);
bool vive_aac_sbr_new_float(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_new_fixed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_sbr_close_float(uint64_t);
bool vive_aac_sbr_close_fixed(uint64_t);
bool vive_aac_sbr_apply_float(uint64_t, uint64_t);
bool vive_aac_sbr_apply_fixed(uint64_t, uint64_t);
#endif
