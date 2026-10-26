/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FLAC_OUTPUT_H
#define VIVE_FLAC_OUTPUT_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

/* A byte limit bounds a checked WAVE data chunk. Raw PCM is read to EOF. */
bool flac_output(FILE *input, FILE *output, unsigned channels, unsigned rate,
                 const uint64_t *byte_limit);
#endif
