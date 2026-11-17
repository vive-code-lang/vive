/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "als_transform_exports.h"

typedef struct ALSMLZInit { void *context; MLZ *mlz; } ALSMLZInit;
bool ff_vive_als_mlz_allocate(uint64_t h, uint64_t count, uint64_t *code)
{
    ALSMLZInit *j = (void *)(uintptr_t)h;
    j->mlz->dict = av_mallocz(count * sizeof(*j->mlz->dict));
    if (j->mlz->dict) j->mlz->context = j->context;
    *code = j->mlz->dict ? 0 : AVERROR(ENOMEM);
    return true;
}
bool ff_vive_als_mlz_message(uint64_t h, uint64_t event, uint64_t a, uint64_t b)
{
    MLZ *mlz = (void *)(uintptr_t)h;
    switch (event) {
    case 0: av_log(mlz->context, AV_LOG_ERROR, "MLZ offset error.\n"); break;
    case 1: av_log(mlz->context, AV_LOG_ERROR, "MLZ dic index error.\n"); break;
    case 2: av_log(mlz->context, AV_LOG_ERROR, "MLZ dic offset error.\n"); break;
    case 3: av_log(mlz->context, AV_LOG_ERROR, "String code %d exceeds maximum value of %d.\n", (int)a, (int)b); break;
    case 5: av_log(mlz->context, AV_LOG_ERROR, "Too many MLZ codes\n"); break;
    }
    return true;
}
av_cold int ff_mlz_init_dict(void *context, MLZ *mlz)
{
    ALSMLZInit job = {context,mlz};
    uint64_t code;
    mlz->bitstream_order = 0;
    return vive_als_mlz_open((uintptr_t)&job, (uint8_t *)mlz, 6*sizeof(int), HAVE_BIGENDIAN, &code) ? (int)code : AVERROR_INVALIDDATA;
}
av_cold void ff_mlz_flush_dict(MLZ *mlz)
{
    vive_als_mlz_clear((uint8_t *)mlz, 6*sizeof(int), (uint8_t *)mlz->dict, TABLE_SIZE * sizeof(*mlz->dict), HAVE_BIGENDIAN);
}
int ff_mlz_decompression(MLZ *mlz, GetBitContext *gb, int size, unsigned char *buff)
{
    uint64_t end, count;
    if (size <= 0) return 0;
    if (!vive_als_mlz_decode((uintptr_t)mlz, gb->buffer, get_bits_bytesize(gb,1),
                             (uint8_t *)mlz, 6*sizeof(int), (uint8_t *)mlz->dict, TABLE_SIZE * sizeof(*mlz->dict),
                             buff, size, get_bits_count(gb), gb->size_in_bits, HAVE_BIGENDIAN, mlz->bitstream_order == 2, &end, &count))
        return 0;
    skip_bits_long(gb,(int)end-get_bits_count(gb));
    return count;
}
