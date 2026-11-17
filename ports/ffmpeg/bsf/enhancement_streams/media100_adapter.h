/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_enhancement_streams.h>

static int filter(AVBSFContext *ctx, AVPacket *out)
{
    AVPacket *in;
    uint64_t size;
    int rc = ff_bsf_get_packet(ctx, &in);
    if (rc < 0)
        return rc;
    rc = av_new_packet(out, in->size + 1024);
    if (rc >= 0) {
        if (vive_enh_media100(in->data, in->size, out->data, out->size,
                             ctx->par_in->width, ctx->par_in->height, &size)) {
            av_shrink_packet(out, size);
            rc = av_packet_copy_props(out, in);
        } else {
            rc = AVERROR_BUG;
        }
    }
    if (rc < 0)
        av_packet_unref(out);
    av_packet_free(&in);
    return rc;
}
