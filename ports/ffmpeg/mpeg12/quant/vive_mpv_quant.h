/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFMPEG_MPV_QUANT_H
#define VIVE_FFMPEG_MPV_QUANT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_mpv_scan_table(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint8_t *, size_t);
bool vive_mpv_inverse_quant(uint8_t *, size_t, const uint8_t *, size_t,
                            const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_mpv_h263_quant(uint8_t *, size_t, const uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t);
#endif
#endif
