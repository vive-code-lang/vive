#ifndef VIVE_H264_IDCT_H
#define VIVE_H264_IDCT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveH264IDCT(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t *);
ViveH264IDCT vive_h264_idct_add;
ViveH264IDCT vive_h264_idct_dc_add;

typedef bool ViveH264Block(uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
typedef bool ViveH264Group(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264Block vive_h264_idct_block;
ViveH264Group vive_h264_idct_group;

typedef bool ViveH264LumaDC(uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t *);
typedef bool ViveH264ChromaDC(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264LumaDC vive_h264_idct_luma_dc;
ViveH264ChromaDC vive_h264_idct_chroma_dc;

#endif
