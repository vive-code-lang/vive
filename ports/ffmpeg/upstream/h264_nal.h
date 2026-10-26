#ifndef VIVE_H264_NAL_H
#define VIVE_H264_NAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_h264_nal_next(const uint8_t *, size_t, uint64_t *);
bool vive_h264_nal_plan(const uint8_t *, size_t, uint64_t *);
bool vive_h264_nal_unpack(const uint8_t *, size_t, uint8_t *, size_t,
                          uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_h264_nal_bits(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

#endif

