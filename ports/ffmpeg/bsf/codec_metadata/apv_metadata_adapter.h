/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <metadata_cbs.h>

METADATA_UNIT(ff_vive_apv_md_unit)

bool ff_vive_apv_md_read(uint64_t content, uint64_t *primaries, uint64_t *transfer,
                         uint64_t *matrix, uint64_t *range)
{
    APVRawFrame *pbu = (void *)(uintptr_t)content;
    APVRawFrameHeader *h = &pbu->frame_header;
    *primaries = h->color_primaries;
    *transfer = h->transfer_characteristics;
    *matrix = h->matrix_coefficients;
    *range = h->full_range_flag;
    return true;
}

bool ff_vive_apv_md_write(uint64_t content, uint64_t primaries, uint64_t transfer,
                          uint64_t matrix, uint64_t range)
{
    APVRawFrame *pbu = (void *)(uintptr_t)content;
    APVRawFrameHeader *h = &pbu->frame_header;
    h->color_description_present_flag = 1;
    h->color_primaries = primaries;
    h->transfer_characteristics = transfer;
    h->matrix_coefficients = matrix;
    h->full_range_flag = range;
    return true;
}

static int apv_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                        CodedBitstreamFragment *frag)
{
    APVMetadataContext *ctx = bsf->priv_data;
    return vive_apv_metadata((uintptr_t)frag, frag->nb_units, ctx->color_primaries,
                             ctx->transfer_characteristics, ctx->matrix_coefficients,
                             ctx->full_range_flag) ? 0 : AVERROR_INVALIDDATA;
}
