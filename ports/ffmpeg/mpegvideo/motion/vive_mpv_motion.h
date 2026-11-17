/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPV_MOTION_H
#define VIVE_FFMPEG_MPV_MOTION_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
#define M_IN const uint8_t *, size_t
#define M_ED uint8_t *, size_t
#define M_U uint64_t
#define M_OUT uint64_t *
bool vive_mpv_motion_parts(M_IN, M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT);
bool vive_mpv_motion_geometry(M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT);
bool vive_mpv_eight_pel(M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT, M_OUT, M_OUT, M_OUT);
bool vive_mpv_eight_tiles(M_IN, M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT, M_OUT);
bool vive_mpv_chroma_four(M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT, M_OUT, M_OUT, M_OUT);
bool vive_mpv_prefetch(M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT, M_OUT);
bool vive_mpv_obmc_blend(M_ED, M_IN, M_IN, M_IN, M_IN, M_IN, M_U, M_U);
bool vive_mpv_obmc_cache(M_IN, M_IN, M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT, M_OUT);
bool vive_mpv_low_geometry(M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT);
bool vive_mpv_low_tiles(M_IN, M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U);
bool vive_mpv_chroma_samples(M_IN, M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT);
bool vive_mpv_chroma_overlapping(M_ED, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_U, M_OUT);
#undef M_IN
#undef M_ED
#undef M_U
#undef M_OUT
#endif
#endif
