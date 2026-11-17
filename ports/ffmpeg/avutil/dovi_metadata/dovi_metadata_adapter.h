/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_METADATA_ADAPTER_H
#define VIVE_DOVI_METADATA_ADAPTER_H
#include "vive_dovi_metadata.h"

bool ff_vive_dvm_alloc(uint64_t, uint64_t *);
bool ff_vive_dvm_size(uint64_t, uint64_t);
bool ff_vive_dvm_layout(uint64_t);

bool ff_vive_dvm_alloc(uint64_t bytes, uint64_t *object)
{
    *object = (uintptr_t)av_mallocz(bytes);
    return true;
}

bool ff_vive_dvm_size(uint64_t address, uint64_t bytes)
{
    *(size_t *)(uintptr_t)address = bytes;
    return true;
}

bool ff_vive_dvm_layout(uint64_t address)
{
    AVDOVIMetadata *metadata = (AVDOVIMetadata *)(uintptr_t)address;
    *metadata = (AVDOVIMetadata){
        .header_offset    = offsetof(AVDOVIMetadataInternal, header),
        .mapping_offset   = offsetof(AVDOVIMetadataInternal, mapping),
        .color_offset     = offsetof(AVDOVIMetadataInternal, color),
        .ext_block_offset = offsetof(AVDOVIMetadataInternal, ext_blocks),
        .ext_block_size   = sizeof(AVDOVIDmData),
    };
    return true;
}

AVDOVIDecoderConfigurationRecord *av_dovi_alloc(size_t *size)
{
    uint64_t object;
    return vive_dovi_metadata_allocate(sizeof(AVDOVIDecoderConfigurationRecord), (uintptr_t)size, 0, &object)
        ? (AVDOVIDecoderConfigurationRecord *)(uintptr_t)object : NULL;
}

AVDOVIMetadata *av_dovi_metadata_alloc(size_t *size)
{
    uint64_t object;
    return vive_dovi_metadata_allocate(sizeof(AVDOVIMetadataInternal), (uintptr_t)size, 1, &object)
        ? (AVDOVIMetadata *)(uintptr_t)object : NULL;
}

AVDOVIDmData *av_dovi_find_level(const AVDOVIMetadata *metadata, uint8_t level)
{
    size_t count = metadata->num_ext_blocks > 0 ? (size_t)metadata->num_ext_blocks : 0;
    size_t stride = metadata->ext_block_size;
    const uint8_t *blocks = count ? (const uint8_t *)av_dovi_get_ext(metadata, 0) : NULL;
    size_t field = offsetof(AVDOVIDmData, level);
    size_t size = count ? (count - 1) * stride + field + 1 : 0;
    uint64_t index;
    return vive_dovi_metadata_level(blocks, size, count, stride, field, level, &index) && index < count
        ? av_dovi_get_ext(metadata, index) : NULL;
}
#endif
