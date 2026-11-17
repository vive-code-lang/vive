/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVC_CAVLC_RESIDUAL_H
#define VIVE_AVC_CAVLC_RESIDUAL_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_cavlc_residual(const uint8_t *data, size_t size, uint64_t job,
                             uint64_t cursor, uint64_t limit, uint64_t mode, uint64_t pattern,
                             uint64_t allowed, uint64_t format, uint64_t depth, uint64_t qp,
                             uint64_t invalid, uint64_t *status);
#endif
bool ff_vive_cavlcr_mode(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_pattern_error(uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_gray(uint64_t);
bool ff_vive_cavlcr_qp_error(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_quant(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cavlcr_clear_dc(uint64_t, uint64_t);
bool ff_vive_cavlcr_clear_cache(uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_luma_dc(uint64_t, uint64_t);
bool ff_vive_cavlcr_block4(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cavlcr_block8(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cavlcr_store_count(uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_chroma_dc(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cavlcr_publish_luma(uint64_t, uint64_t);
bool ff_vive_cavlcr_finish(uint64_t);
#endif
