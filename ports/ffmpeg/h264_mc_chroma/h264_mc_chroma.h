#ifndef VIVE_H264_MC_CHROMA_H
#define VIVE_H264_MC_CHROMA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool ViveH264MCChroma(const uint8_t *, size_t, uint8_t *, size_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
typedef bool ViveH264MCChromaShared(uint8_t *, size_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                    uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
ViveH264MCChroma vive_h264_mc_chroma;
ViveH264MCChromaShared vive_h264_mc_chroma_shared;
#endif
