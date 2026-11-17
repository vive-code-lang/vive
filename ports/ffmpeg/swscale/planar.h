/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_SWS_PLANAR_H
#define VIVE_SWS_PLANAR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum ViveSwsPlanar { VIVE_SWS_YUV420P, VIVE_SWS_YUV422P, VIVE_SWS_YUV444P };
enum ViveSwsRGB { VIVE_SWS_RGB_24, VIVE_SWS_BGR_24, VIVE_SWS_RGB0,
                  VIVE_SWS_BGR0, VIVE_SWS_RGBA_32, VIVE_SWS_BGRA_32 };
enum ViveSwsArithmetic { VIVE_SWS_PORTABLE, VIVE_SWS_AARCH64, VIVE_SWS_X86_SSSE3, VIVE_SWS_X86_MMXEXT };

/* Matrix/range/location are AVColorSpace, AVColorRange and AVChromaLocation
 * values. Views start at their lowest address. Pass each signed pitch as its
 * uint64_t representation. Success publishes the physical destination extent. */
bool vive_sws_planar_rgb(const uint8_t *y, size_t ny, const uint8_t *u, size_t nu,
                         const uint8_t *v, size_t nv, uint8_t *dst, size_t nd,
                         uint64_t planar, uint64_t packed, uint64_t matrix, uint64_t range,
                         uint64_t location, uint64_t arithmetic, uint64_t width, uint64_t height,
                         uint64_t ys, uint64_t us, uint64_t vs, uint64_t ds, uint64_t *written);

#endif
