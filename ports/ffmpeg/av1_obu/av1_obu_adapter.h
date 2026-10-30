/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AV1_OBU_ADAPTER_H
#define VIVE_AV1_OBU_ADAPTER_H

#ifdef VIVE_AV1_OBU_LOCAL
#include VIVE_AV1_OBU_LOCAL
#else
#include "av1_obu_vive.h"
#include "value-results/vive_av1_obu_header_value.h"
#include "value-results/vive_av1_sized_obu_header.h"
#include "value-results/vive_av1_obu_payload_bits.h"
#include "value-results/vive_av1_obu_filter_next.h"
#include "value-results/vive_av1_obu_filter_plan.h"
#include "value-results/vive_av1_config_record.h"
#include "value-results/vive_av1_sequence_payload.h"
#include "value-results/vive_av1_sequence_unit.h"
#include "value-results/vive_av1_config_next.h"
#include "value-results/vive_av1_config_header.h"
#endif

static inline int parse_obu_header(const uint8_t *data, int length,
                                   int64_t *payload, int *start, int *kind,
                                   int *temporal, int *spatial)
{
    if (!data || length < 0)
        return AVERROR_INVALIDDATA;
    struct vive_av1_obu_header_value_result header = vive_av1_obu_header_value(data, length);
    if (!header.ok)
        return AVERROR_INVALIDDATA;
    *payload = header.out_payload;
    *start = header.out_start;
    *kind = header.out_kind;
    *temporal = header.out_temporal;
    *spatial = header.out_spatial;
    return header.out_total;
}

static inline int get_obu_bit_length(const uint8_t *data, int length, int kind)
{
    struct vive_av1_obu_payload_bits_result payload = vive_av1_obu_payload_bits(data, length, kind);
    if (!payload.ok)
        return AVERROR(ERANGE);
    return payload.out_bits;
}

#endif

