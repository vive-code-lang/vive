/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_MC_LUMA_H
#define VIVE_H264_MC_LUMA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveH264QpelPredict(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t big, uint64_t *);
typedef bool ViveH264QpelWrite(const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t big, uint64_t *);
ViveH264QpelPredict vive_h264_qpel_predict;
ViveH264QpelWrite vive_h264_qpel_write;
#endif
