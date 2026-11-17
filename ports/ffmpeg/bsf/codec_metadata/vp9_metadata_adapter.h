/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_metadata.h>

static VP9RawFrameHeader *md_frame(uint64_t fragment, uint64_t index)
{
    CodedBitstreamFragment *frag = (void *)(uintptr_t)fragment;
    VP9RawFrame *frame = frag->units[index].content;
    return &frame->header;
}

bool ff_vive_vp9_md_frame(uint64_t fragment, uint64_t index, uint64_t *profile,
                          uint64_t *type, uint64_t *intra, uint64_t *space, uint64_t *range)
{
    VP9RawFrameHeader *h = md_frame(fragment, index);
    *profile = h->profile_high_bit << 1 | h->profile_low_bit;
    *type = h->frame_type;
    *intra = h->intra_only;
    *space = h->color_space;
    *range = h->color_range;
    return true;
}

bool ff_vive_vp9_md_color(uint64_t fragment, uint64_t index, uint64_t space, uint64_t range)
{
    VP9RawFrameHeader *h = md_frame(fragment, index);
    h->color_space = space;
    h->color_range = range;
    return true;
}

bool ff_vive_vp9_md_warning(uint64_t bsf, uint64_t kind)
{
    const char *text = kind == 2 ? "Warning: RGB incompatible with profiles 0 and 2.\n" :
                       kind == 1 ? "Warning: Color space RGB implicitly sets color range to PC range.\n" :
                                   "Warning: Intra-only frames in profile 0 are automatically BT.601.\n";
    av_log((void *)(uintptr_t)bsf, AV_LOG_WARNING, "%s", text);
    return true;
}

static int vp9_metadata_update_fragment(AVBSFContext *bsf, AVPacket *pkt,
                                        CodedBitstreamFragment *frag)
{
    VP9MetadataContext *ctx = bsf->priv_data;
    uint64_t warnings;
    if (!vive_vp9_metadata((uintptr_t)bsf, (uintptr_t)frag, frag->nb_units,
                           ctx->color_space, ctx->color_range, ctx->color_warnings, &warnings))
        return AVERROR_INVALIDDATA;
    ctx->color_warnings = warnings;
    return 0;
}
