/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include VIVE_FFMPEG_TIMESTAMP_LOCAL
#include <limits.h>
#include "libavutil/intfloat.h"

bool ff_vive_timestamp_print(uint8_t *buf, size_t size, uint64_t ts, uint64_t num,
                             uint64_t den, uint64_t *written)
{
    uint64_t raw, digits;
    if (!vive_ff_timestamp_number(ts, num, den, &raw, &digits)) return false;
    *written = snprintf((char *)buf, size, "%.*f", (int)digits, av_int2double(raw));
    return true;
}
char *av_ts_make_time_string2(char *buf, int64_t ts, AVRational tb)
{
    vive_ff_timestamp_text((uint8_t *)buf, AV_TS_MAX_STRING_SIZE, ts,
                           (uint64_t)(int64_t)tb.num, (uint64_t)(int64_t)tb.den, CHAR_MIN < 0 ? 128 : 0);
    return buf;
}
