/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_DECODER_H
#define VIVE_MPA_DECODER_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct ViveMpaDecoderHost ViveMpaDecoderHost;
typedef int MpaChannelStep(ViveMpaDecoderHost *, unsigned ch, unsigned gr);
typedef struct ViveMpaDecoderOps {
    int (*float_dsp)(ViveMpaDecoderHost *);
    void (*configure)(ViveMpaDecoderHost *, bool packed, bool adu);
    void (*input)(ViveMpaDecoderHost *, unsigned offset, unsigned bytes, unsigned samples, bool crc);
    int (*side)(ViveMpaDecoderHost *, int *granules, int *back);
    int (*history_begin)(ViveMpaDecoderHost *, int back, int granules, int *first);
    int (*scales)(ViveMpaDecoderHost *, unsigned ch, unsigned gr, int *start, int *length);
    MpaChannelStep *exponents;
    int (*entropy)(ViveMpaDecoderHost *, unsigned ch, unsigned gr, int end);
    int (*stereo)(ViveMpaDecoderHost *, unsigned gr);
    MpaChannelStep *reorder, *antialias, *hybrid;
    int (*position)(ViveMpaDecoderHost *);
    void (*skip)(ViveMpaDecoderHost *, int delta);
    int (*subbands)(ViveMpaDecoderHost *);
    int (*history_finish)(ViveMpaDecoderHost *, int slots);
    int (*output)(ViveMpaDecoderHost *);
    int (*layout)(ViveMpaDecoderHost *);
    int (*synthesize)(ViveMpaDecoderHost *, unsigned ch, unsigned slot,
                      unsigned plane, unsigned offset, unsigned stride);
} ViveMpaDecoderOps;

struct ViveMpaDecoderHost { const ViveMpaDecoderOps *ops; };
bool vive_mpa_decoder_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mpa_decoder_flush(uint8_t *, size_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_mpa_decoder_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
