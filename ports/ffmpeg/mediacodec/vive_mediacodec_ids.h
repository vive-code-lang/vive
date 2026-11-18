/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <mediacodec_format.h>
static const uint32_t ff_vive_android_codec_ids[] = {
    AV_CODEC_ID_VP9, AV_CODEC_ID_MPEG4, AV_CODEC_ID_H264, AV_CODEC_ID_HEVC, AV_CODEC_ID_AV1,
};
#define VIVE_ANDROID_CODEC_IDS (const uint8_t *)ff_vive_android_codec_ids, sizeof(ff_vive_android_codec_ids), HAVE_BIGENDIAN
