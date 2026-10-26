#ifndef VIVE_H264_PRED_H
#define VIVE_H264_PRED_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
typedef bool ViveH264Pred(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264Pred vive_h264_pred_square;
ViveH264Pred vive_h264_pred_chroma;
typedef bool ViveH264Direction(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264Direction vive_h264_pred_direction4;
typedef bool ViveH264Luma8(uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264Luma8 vive_h264_pred_luma8;
#endif
