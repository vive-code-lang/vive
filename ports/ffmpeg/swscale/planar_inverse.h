/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SWS_PLANAR_INVERSE_H
#define VIVE_SWS_PLANAR_INVERSE_H

#include "planar.h"

/* Publish the physical extents of the writable Y, U and V planes together. */
bool vive_sws_rgb_planar(const uint8_t *src, size_t ns, uint8_t *y, size_t ny,
                         uint8_t *u, size_t nu, uint8_t *v, size_t nv,
                         uint64_t planar, uint64_t packed, uint64_t matrix, uint64_t range,
                         uint64_t location, uint64_t arithmetic, uint64_t width, uint64_t height,
                         uint64_t ss, uint64_t ys, uint64_t us, uint64_t vs,
                         uint64_t *y_written, uint64_t *u_written, uint64_t *v_written);

#endif
