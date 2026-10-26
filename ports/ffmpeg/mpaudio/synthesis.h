/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MPAUDIO_SYNTHESIS_H
#define VIVE_MPAUDIO_SYNTHESIS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_mp3_dct32_fixed(const uint8_t *subband, size_t band_bytes, uint8_t *out, size_t out_bytes,
                          uint8_t *scratch, size_t scratch_bytes, uint64_t big_endian, uint64_t *words);
/* subband and scratch span 32 words, history spans 1,024 words. Offset
   selects one of the sixteen 32-word slots in the first 512. Stride counts
   int16 samples. The input and emitted PCM use the selected byte order.
   History and offset belong to each channel; dither follows call order. */
bool vive_mp3_synth_fixed(const uint8_t *subband, size_t band_bytes, uint8_t *history, size_t history_bytes,
                          uint8_t *scratch, size_t scratch_bytes, uint8_t *pcm, size_t pcm_bytes,
                          uint64_t offset, uint64_t dither, uint64_t stride, uint64_t big_endian,
                          uint64_t *next_offset, uint64_t *next_dither);
#endif
