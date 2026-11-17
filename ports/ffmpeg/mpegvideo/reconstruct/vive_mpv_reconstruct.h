/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPV_RECONSTRUCT_H
#define VIVE_FFMPEG_MPV_RECONSTRUCT_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define R_IN const uint8_t *, size_t
#define R_ED uint8_t *, size_t
#define R_U uint64_t
#define R_OUT uint64_t *
bool vive_mpv_mark_mb(R_ED, R_ED, R_U, R_U, R_U, R_U, R_U, R_U);
bool vive_mpv_prediction(R_IN, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U,
                         R_OUT, R_OUT, R_OUT, R_OUT, R_OUT);
bool vive_mpv_residual(R_IN, R_ED, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U, R_U,
                       R_OUT, R_OUT, R_OUT, R_OUT, R_OUT);
#undef R_OUT
#undef R_U
#undef R_ED
#undef R_IN
#endif
#endif
