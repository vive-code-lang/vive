/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include "libavutil/dovi_meta.h"
#include "libavutil/mem.h"

int main(void)
{
    size_t cb = 77, mb = 99;
    av_max_alloc(1);
    if (av_dovi_alloc(&cb) || av_dovi_metadata_alloc(&mb) || cb != 77 || mb != 99)
        return 1;
    av_max_alloc(SIZE_MAX);
    AVDOVIDecoderConfigurationRecord *cfg = av_dovi_alloc(&cb);
    AVDOVIMetadata *metadata = av_dovi_metadata_alloc(&mb);
    if (!cfg || !metadata)
        return 2;
    fwrite(&cb, sizeof(cb), 1, stdout);
    fwrite(&mb, sizeof(mb), 1, stdout);
    fwrite(cfg, 1, cb, stdout);
    fwrite(metadata, 1, mb, stdout);
    av_free(cfg);
    av_free(metadata);
    av_free(av_dovi_alloc(NULL));
    av_free(av_dovi_metadata_alloc(NULL));
    size_t align = _Alignof(AVDOVIDmData);
    const size_t strides[] = {align, 4 * align, sizeof(AVDOVIDmData), sizeof(AVDOVIDmData) + 3 * align};
    size_t offset = (sizeof(*metadata) + align - 1) / align * align;
    for (unsigned k = 0; k < sizeof(strides) / sizeof(strides[0]); k++) {
        size_t stride = strides[k];
        metadata = av_mallocz(offset + AV_DOVI_MAX_EXT_BLOCKS * stride);
        if (!metadata)
            return 2;
        metadata->ext_block_offset = offset;
        metadata->ext_block_size = stride;
        for (int i = 0; i < AV_DOVI_MAX_EXT_BLOCKS; i++)
            av_dovi_get_ext(metadata, i)->level = (i + i / 3) % 17;
        for (int n = -1; n <= AV_DOVI_MAX_EXT_BLOCKS; n++) {
            metadata->num_ext_blocks = n;
            for (unsigned level = 0; level <= UINT8_MAX; level++) {
                const AVDOVIDmData *first = av_dovi_find_level(metadata, level);
                size_t pos = first ? ((const uint8_t *)first - (const uint8_t *)metadata - offset) / stride + 1 : 0;
                putchar(pos);
            }
        }
        av_free(metadata);
    }
    return ferror(stdout);
}
