/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_subtitle_transport.h>

static int ff_smpte436m_to_eia608_filter(AVBSFContext *ctx, AVPacket *out)
{
    AVPacket *in;
    uint64_t reason, offset, size;
    int ret = ff_bsf_get_packet(ctx, &in);
    if (ret < 0)
        return ret;
    ret = AVERROR_INVALIDDATA;
    if (!vive_caption_decode(in->data, in->size, &reason, &offset, &size))
        goto done;
    switch (reason) {
    case 0:
        ret = av_new_packet(out, size);
        if (ret < 0)
            break;
        ret = av_packet_copy_props(out, in);
        if (ret >= 0)
            memcpy(out->data, in->data + offset, size);
        break;
    case 1:
        ret = AVERROR(EAGAIN);
        break;
    case 2:
        av_log(ctx, AV_LOG_ERROR,
               "decoding an ANC packet using the 10-bit SMPTE 436M sample coding isn't implemented.\n");
        ret = AVERROR_PATCHWELCOME;
        break;
    case 3:
        av_log(ctx, AV_LOG_ERROR, "wrong cdp identifier %x\n", (unsigned)offset);
        break;
    case 4:
        av_log(ctx, AV_LOG_ERROR, "not enough bytes in cdp\n");
        break;
    }
done:
    if (ret < 0)
        av_packet_unref(out);
    av_packet_free(&in);
    return ret;
}
