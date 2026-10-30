/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_OBU_ADAPTER_H
#define VIVE_AV1_OBU_ADAPTER_H

#ifdef VIVE_AV1_OBU_LOCAL
#include VIVE_AV1_OBU_LOCAL
#else
#include "av1_obu_vive.h"
#endif

static inline int ff_vive_parse_obu_header(const uint8_t *data, int length,
                                           int64_t *payload, int *start, int *kind,
                                           int *temporal, int *spatial)
{
    struct {
        uint64_t total, offset, size, type, temporal_id, spatial_id;
    } header;
    if (!data || length < 0 ||
        !vive_av1_obu_header(data, length, &header.total, &header.offset, &header.size,
                             &header.type, &header.temporal_id, &header.spatial_id))
        return AVERROR_INVALIDDATA;

    *payload = header.size;
    *start = header.offset;
    *kind = header.type;
    *temporal = header.temporal_id;
    *spatial = header.spatial_id;
    return header.total;
}

#endif

