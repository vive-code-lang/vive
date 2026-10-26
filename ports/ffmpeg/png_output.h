/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_PNG_OUTPUT_H
#define VIVE_PNG_OUTPUT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool png_output_layout(const char *format, uint64_t *layout);

/* Validate the complete raw frame before opening an output file. */
bool vive_png_encode_plan(const uint8_t *frame, size_t length, uint64_t width,
                          uint64_t height, uint64_t layout, uint64_t pred,
                          uint64_t adam7, uint64_t *row_bytes);

/* Emit one PNG to a writable stream. A write failure can leave a prefix. */
bool png_output(FILE *file, const uint8_t *frame, size_t length, uint64_t width,
                uint64_t height, uint64_t layout, unsigned pred, bool adam7);

#endif
