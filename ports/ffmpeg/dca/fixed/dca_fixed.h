/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DCA_FIXED_H
#define VIVE_DCA_FIXED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VIVE_DCA_NORMS(X) X(13) X(16) X(20) X(21) X(23)
#define VIVE_DCA_PRODUCTS(X) X(15) X(16) X(17) X(22) X(23) X(31) X(32)
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_dca_normalize(uint64_t, uint64_t, uint64_t *);
bool vive_dca_multiply(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_dca_clip23(uint64_t, uint64_t *);
bool vive_dca_history(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t);
#define DCA_NORM(N) bool vive_dca_norm##N(uint64_t, uint64_t *);
#define DCA_PRODUCT(N) bool vive_dca_mul##N(uint64_t, uint64_t, uint64_t *);
VIVE_DCA_NORMS(DCA_NORM)
VIVE_DCA_PRODUCTS(DCA_PRODUCT)
#undef DCA_NORM
#undef DCA_PRODUCT
#endif
#endif
