/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FLAC_OUTPUT_H
#define VIVE_FLAC_OUTPUT_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* U8, S16LE, S24LE/BE or S32LE. Zero mask uses the raw PCM default.
   A byte limit bounds a checked WAVE data chunk. Raw PCM is read to EOF. */
bool flac_output(FILE *input, FILE *output, unsigned format, unsigned channels,
                 unsigned rate, uint64_t channel_mask, const uint64_t *byte_limit);
#endif
