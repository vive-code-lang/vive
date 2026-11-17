/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_decode.h>

typedef struct FFViveHevcDecode {
    HEVCContext *s;
    AVPacket *in;
    AVFrame *out;
    H2645NAL *nal;
    GetBitContext bits;
    uint8_t *side;
    size_t side_size;
} FFViveHevcDecode;

static inline FFViveHevcDecode *decode_job(uint64_t word)
{
    return (FFViveHevcDecode *)(uintptr_t)word;
}

static int find_finish_setup_nal(const HEVCContext *s)
{
    FFViveHevcDecode job = { .s = (HEVCContext *)s };
    uint64_t index;
    vive_hevc_setup_index((uintptr_t)&job, &index);
    return index;
}
