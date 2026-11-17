#ifndef VIVE_FFMPEG_H264_ENTROPY_H
#define VIVE_FFMPEG_H264_ENTROPY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_h264_cavlc(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                     uint8_t *, size_t, uint64_t *);
bool vive_h264_cavlc_apply(const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cavlc_token(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_h264_registered_coefficients(const uint8_t *, size_t, const uint8_t *, size_t,
                                       const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                       uint64_t, uint64_t, uint64_t *, uint64_t *);
#endif
