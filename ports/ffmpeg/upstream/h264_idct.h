#ifndef VIVE_H264_IDCT_H
#define VIVE_H264_IDCT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveH264IDCT(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
ViveH264IDCT vive_h264_idct_add;
ViveH264IDCT vive_h264_idct_dc_add;

#endif
