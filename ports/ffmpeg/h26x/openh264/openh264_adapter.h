/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_openh264.h>

static int libopenh264_to_ffmpeg_log_level(int level)
{
    uint64_t value;
    return vive_oh_log_level(level,&value) ? (int)value : AV_LOG_QUIET;
}
