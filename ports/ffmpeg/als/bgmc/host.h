/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bgmc_exports.h"

typedef struct {
    void *log;
    uint8_t **lut;
    int **tags;
} ViveBGMC;

static inline ViveBGMC *bgmc_job(uint64_t raw)
{
    return (ViveBGMC *)(uintptr_t)raw;
}

bool ff_vive_bgmc_alloc(uint64_t raw, uint64_t index, uint64_t bytes, uint64_t *present)
{
    ViveBGMC *j = bgmc_job(raw);
    void *p = av_malloc(bytes);
    if (index)
        *j->tags = p;
    else
        *j->lut = p;
    *present = p != NULL;
    return true;
}

bool ff_vive_bgmc_free(uint64_t raw, uint64_t index)
{
    ViveBGMC *j = bgmc_job(raw);
    if (index)
        av_freep(j->tags);
    else
        av_freep(j->lut);
    return true;
}

bool ff_vive_bgmc_reset(uint64_t raw)
{
    memset(*bgmc_job(raw)->tags, -1, 4 * sizeof(int));
    return true;
}

bool ff_vive_bgmc_log(uint64_t raw)
{
    av_log(bgmc_job(raw)->log, AV_LOG_ERROR, "Allocating buffer memory failed.\n");
    return true;
}

av_cold int ff_bgmc_init(void *logctx, uint8_t **lut, int **tags)
{
    ViveBGMC job = { logctx, lut, tags };
    uint64_t status;
    return vive_als_bgmc_open((uintptr_t)&job, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

av_cold void ff_bgmc_end(uint8_t **lut, int **tags)
{
    ViveBGMC job = { NULL, lut, tags };
    av_assert0(vive_als_bgmc_close((uintptr_t)&job));
}

int ff_bgmc_decode_init(GetBitContext *gb, unsigned *h, unsigned *l, unsigned *v)
{
    uint64_t pos, high, low, value;
    size_t len = (((size_t)gb->size_in_bits + 7) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE;
    if (!vive_als_bgmc_start(gb->buffer, len, gb->index, gb->size_in_bits, &pos, &high, &low, &value))
        return AVERROR_INVALIDDATA;
    gb->index = pos;
    *h = high;
    *l = low;
    *v = value;
    return 0;
}

void ff_bgmc_decode_end(GetBitContext *gb)
{
    uint64_t pos;
    av_assert0(vive_als_bgmc_end(gb->index, &pos));
    gb->index = pos;
}

void ff_bgmc_decode(GetBitContext *gb, unsigned count, int32_t *dst, int delta, unsigned sx,
                    unsigned *h, unsigned *l, unsigned *v, uint8_t *lut, int *tags)
{
    uint64_t pos, high, low, value;
    size_t len = (((size_t)gb->size_in_bits + 7) >> 3) + AV_INPUT_BUFFER_PADDING_SIZE;
    av_assert0(vive_als_bgmc_decode(gb->buffer, len, (uint8_t *)dst, (size_t)count * sizeof(*dst),
                                    lut, 4096, (uint8_t *)tags, 4 * sizeof(*tags), gb->index,
                                    gb->size_in_bits, count, delta, sx, *h, *l, *v, HAVE_BIGENDIAN,
                                    &pos, &high, &low, &value));
    gb->index = pos;
    *h = high;
    *l = low;
    *v = value;
}
