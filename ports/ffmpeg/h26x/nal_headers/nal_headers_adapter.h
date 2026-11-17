/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_NAL_HEADERS_LOCAL
#include VIVE_NAL_HEADERS_LOCAL
#else
#include <vive_nal_headers.h>
#endif

enum FFViveNALFormat { FF_VIVE_AVC, FF_VIVE_HEVC, FF_VIVE_VVC, FF_VIVE_LCEVC };

static int vive_read_nal_header(H2645NAL *nal, enum FFViveNALFormat format)
{
    uint64_t used, valid, kind, ref, layer, time;
    if (!vive_h26x_header(show_bits(&nal->gb, 16), format, nal->type, nal->ref_idc,
                          nal->nuh_layer_id, nal->temporal_id, &used, &valid,
                          &kind, &ref, &layer, &time))
        return AVERROR_INVALIDDATA;
    skip_bits(&nal->gb, used);
    nal->type = kind;
    nal->ref_idc = ref;
    nal->nuh_layer_id = layer;
    nal->temporal_id = (int32_t)time;
    return valid ? 0 : AVERROR_INVALIDDATA;
}
