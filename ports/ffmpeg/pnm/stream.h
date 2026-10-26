#ifndef VIVE_PNM_STREAM_H
#define VIVE_PNM_STREAM_H

#include "../swscale/image_buffer.h"
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

enum { PNM_STREAM_OTHER = -1 };

/* Fresh input stays caller-owned. Auto detection restores a non-Netpbm first byte.
 * UINT64_MAX permits all frames. Output and completed frames survive a later
 * error. Stock's default decoder error-rate exit is 69; -xerror uses 183. */
int pnm_stream_decode(FILE *input, const char *dest, bool overwrite, const char *decoder,
                      const char *pixel_format, uint64_t frames, bool exit_on_error,
                      struct ViveImageTarget target);

#endif
