/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SVQ3_MACROBLOCK_H
#define VIVE_SVQ3_MACROBLOCK_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_svq3_macroblock(uint64_t ctx, const uint8_t *, size_t, const uint8_t *, size_t,
                          uint64_t raw, uint64_t x, uint64_t y, uint64_t picture,
                          uint64_t adaptive, uint64_t qp, uint64_t *result);
bool vive_svq3_mb_precision(const uint8_t *, size_t, uint8_t *, size_t, uint64_t half,
                            uint64_t third, uint64_t *mode);
bool vive_svq3_mb_residual_golomb(const uint8_t *, size_t, uint8_t *, size_t, uint64_t signed_code, uint64_t *value);
bool vive_svq3_mb_neighbors(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t x, uint64_t y,
                            uint64_t mb, uint64_t width, uint64_t stride, uint64_t pitch, uint64_t big);
bool vive_svq3_mb_zero_motion(uint8_t *, size_t, uint64_t x, uint64_t y, uint64_t pitch);
bool vive_svq3_mb_reset(uint8_t *, size_t, uint8_t *, size_t, uint64_t at, uint64_t kind, uint64_t picture);
bool vive_svq3_mb_small(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *,
                        size_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t x, uint64_t y,
                        uint64_t mb, uint64_t stride, uint64_t raw, uint64_t big, uint64_t *top,
                        uint64_t *left, uint64_t *fault, uint64_t *detail);
bool vive_svq3_mb_prepare_coeff(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                                uint64_t slot, uint64_t separate, uint64_t mark);
#endif
bool ff_vive_svmb_availability(uint64_t, uint64_t, uint64_t);
bool ff_vive_svmb_check_small(uint64_t);
bool ff_vive_svmb_chroma_mode(uint64_t);
bool ff_vive_svmb_code(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svmb_coeff(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svmb_colocated(uint64_t, uint64_t *);
bool ff_vive_svmb_commit(uint64_t, uint64_t, uint64_t);
bool ff_vive_svmb_direct(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_svmb_large(uint64_t, uint64_t, uint64_t *);
bool ff_vive_svmb_motion(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_svmb_neighbors(uint64_t, uint64_t);
bool ff_vive_svmb_precision(uint64_t, uint64_t *);
bool ff_vive_svmb_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_svmb_reset(uint64_t, uint64_t);
bool ff_vive_svmb_set_qp(uint64_t, uint64_t);
bool ff_vive_svmb_small(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_svmb_zero_motion(uint64_t, uint64_t);
#endif
