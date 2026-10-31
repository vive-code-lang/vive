/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DNXHD_ADAPTER_H
#define VIVE_DNXHD_ADAPTER_H

#ifdef VIVE_DNXHD_LOCAL
#include VIVE_DNXHD_LOCAL
#else
#include "dnxhd_vive.h"
#include "value-results/vive_dnxhd_header_prefix.h"
#include "value-results/vive_dnxhd_frame_end.h"
#include "value-results/vive_dnxhd_encoder_layout.h"
#include "value-results/vive_dnxhd_decode_rows.h"
#include "value-results/vive_dnxhd_row_offset.h"
#endif

static av_always_inline uint64_t ff_dnxhd_check_header_prefix_hr(uint64_t prefix)
{
    return vive_dnxhd_hr_prefix(prefix) ? prefix : 0;
}

static av_always_inline uint64_t ff_dnxhd_check_header_prefix(uint64_t prefix)
{
    return vive_dnxhd_prefix(prefix) ? prefix : 0;
}

static av_always_inline uint64_t ff_dnxhd_parse_header_prefix(const uint8_t *buf)
{
    struct vive_dnxhd_header_prefix_result header = vive_dnxhd_header_prefix(buf, 5);
    return header.ok ? header.out_prefix : 0;
}

#endif
