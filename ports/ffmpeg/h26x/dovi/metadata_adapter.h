/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdbool.h>
#include <stdint.h>
#include <vive_dovi.h>

bool ff_vive_dvmeta_sources(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_dvmeta_allocate(uint64_t *, uint64_t *);
bool ff_vive_dvmeta_headers(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_dvmeta_list(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_dvmeta_append(uint64_t, uint64_t, uint64_t);
bool ff_vive_dvmeta_buffer(uint64_t, uint64_t, uint64_t *);
bool ff_vive_dvmeta_attach(uint64_t, uint64_t);
bool ff_vive_dvmeta_free(uint64_t);
bool ff_vive_dvmeta_release(uint64_t);

bool ff_vive_dvmeta_sources(uint64_t ctx, uint64_t *mapping, uint64_t *color,
                            uint64_t *extensions)
{
    const DOVIContext *s = (const DOVIContext *)(uintptr_t)ctx;
    *mapping = (uintptr_t)s->mapping;
    *color = (uintptr_t)s->color;
    *extensions = (uintptr_t)s->ext_blocks;
    return true;
}

bool ff_vive_dvmeta_allocate(uint64_t *data, uint64_t *size)
{
    size_t bytes;
    AVDOVIMetadata *meta = av_dovi_metadata_alloc(&bytes);
    if (!meta)
        return false;
    *data = (uintptr_t)meta;
    *size = bytes;
    return true;
}

bool ff_vive_dvmeta_headers(uint64_t data, uint64_t ctx, uint64_t mapping, uint64_t color)
{
    AVDOVIMetadata *meta = (AVDOVIMetadata *)(uintptr_t)data;
    const DOVIContext *s = (const DOVIContext *)(uintptr_t)ctx;
    const AVDOVIDataMapping *map = (const AVDOVIDataMapping *)(uintptr_t)mapping;
    const AVDOVIColorMetadata *cm = (const AVDOVIColorMetadata *)(uintptr_t)color;
    /* libavutil may return larger structures than the compile-time headers. */
#define DV_COPY_KNOWN(type, dst, src, last) \
    memcpy(dst, src, offsetof(type, last) + sizeof((src)->last))
    DV_COPY_KNOWN(AVDOVIRpuDataHeader, av_dovi_get_header(meta), &s->header, ext_mapping_idc_5_7);
    DV_COPY_KNOWN(AVDOVIDataMapping, av_dovi_get_mapping(meta), map, nlq_pivots);
    DV_COPY_KNOWN(AVDOVIColorMetadata, av_dovi_get_color(meta), cm, source_diagonal);
#undef DV_COPY_KNOWN
    return true;
}

bool ff_vive_dvmeta_list(uint64_t extensions, uint64_t dynamic, uint64_t *first, uint64_t *count)
{
    const DOVIExt *ext = (const DOVIExt *)(uintptr_t)extensions;
    *first = (uintptr_t)(dynamic ? ext->dm_dynamic : ext->dm_static);
    *count = FFMAX(0, dynamic ? ext->num_dynamic : ext->num_static);
    return true;
}

bool ff_vive_dvmeta_append(uint64_t data, uint64_t first, uint64_t i)
{
    AVDOVIMetadata *meta = (AVDOVIMetadata *)(uintptr_t)data;
    const AVDOVIDmData *src = (const AVDOVIDmData *)(uintptr_t)first;
    memcpy(av_dovi_get_ext(meta, meta->num_ext_blocks++), &src[i],
           FFMIN(sizeof(*src), meta->ext_block_size));
    return true;
}

bool ff_vive_dvmeta_buffer(uint64_t data, uint64_t size, uint64_t *buffer)
{
    AVBufferRef *ref = av_buffer_create((uint8_t *)(uintptr_t)data, size, NULL, NULL, 0);
    *buffer = (uintptr_t)ref;
    return true;
}

bool ff_vive_dvmeta_attach(uint64_t frame, uint64_t buffer)
{
    return av_frame_new_side_data_from_buf((AVFrame *)(uintptr_t)frame,
                                           AV_FRAME_DATA_DOVI_METADATA,
                                           (AVBufferRef *)(uintptr_t)buffer) != NULL;
}

bool ff_vive_dvmeta_free(uint64_t data)
{
    av_free((void *)(uintptr_t)data);
    return true;
}

bool ff_vive_dvmeta_release(uint64_t buffer)
{
    AVBufferRef *ref = (AVBufferRef *)(uintptr_t)buffer;
    av_buffer_unref(&ref);
    return true;
}

int ff_dovi_get_metadata(DOVIContext *s, AVDOVIMetadata **out)
{
    uint64_t data, size;
    if (!vive_dovi_get_metadata((uintptr_t)s, &data, &size))
        return AVERROR(ENOMEM);
    if (size)
        *out = (AVDOVIMetadata *)(uintptr_t)data;
    return size;
}

int ff_dovi_attach_side_data(DOVIContext *s, AVFrame *frame)
{
    return vive_dovi_attach_metadata((uintptr_t)s, (uintptr_t)frame) ? 0 : AVERROR(ENOMEM);
}
