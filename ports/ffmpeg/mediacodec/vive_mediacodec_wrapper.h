/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_mediacodec_ids.h>
#include "libavutil/avassert.h"

bool ff_vive_mediacodec_set_int(uint64_t format, uint64_t key, uint64_t value)
{
    static const char *const names[] = {
        "width", "height", "channel-count", "sample-rate", "operating-rate", "bitrate", "bitrate-mode", "quality",
        "video-qp-i-min", "video-qp-p-min", "video-qp-b-min", "video-qp-i-max", "video-qp-p-max", "video-qp-b-max",
        "frame-rate", "i-frame-interval", "profile", "level", "max-bframes",
    };
    ff_AMediaFormat_setInt32((FFAMediaFormat *)(uintptr_t)format, names[key], (int32_t)value);
    return true;
}

int ff_AMediaCodecProfile_getProfileFromAVCodecContext(AVCodecContext *ctx)
{
    uint64_t profile;
    av_assert0(vive_media_codec_profile(VIVE_ANDROID_CODEC_IDS, ctx->codec_id, ctx->profile, &profile));
    return (int)profile;
}
