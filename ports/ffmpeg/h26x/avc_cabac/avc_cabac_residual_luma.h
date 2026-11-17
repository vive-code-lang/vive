/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CABAC_RESIDUAL_LUMA_H
#define VIVE_AVC_CABAC_RESIDUAL_LUMA_H
#include <stdbool.h>
#include <stdint.h>

bool ff_vive_avc_luma_clear_dc(uint64_t job, uint64_t plane);
bool ff_vive_avc_luma_clear_cache(uint64_t job, uint64_t block, uint64_t side);
bool ff_vive_avc_luma_dc(uint64_t job, uint64_t plane, uint64_t category, uint64_t block);
bool ff_vive_avc_luma_read4(uint64_t job, uint64_t category, uint64_t block,
                            uint64_t bank, uint64_t qp, uint64_t skip);
bool ff_vive_avc_luma_read8(uint64_t job, uint64_t category, uint64_t block,
                            uint64_t bank, uint64_t qp);
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cabac_luma_residual(uint64_t job, uint64_t plane, uint64_t intra16,
                                  uint64_t intra, uint64_t large, uint64_t pattern,
                                  uint64_t luma_qp, uint64_t cb_qp, uint64_t cr_qp);
#endif
#endif
