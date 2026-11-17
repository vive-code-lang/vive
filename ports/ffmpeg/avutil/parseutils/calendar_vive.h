/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/intreadwrite.h"
#include "vive_calendar.h"

bool ff_vive_calendar_now(uint64_t *result)
{
    *result = av_gettime();
    return true;
}

bool ff_vive_calendar_local_day(uint64_t raw, uint64_t *year, uint64_t *month, uint64_t *day)
{
    time_t now = (time_t)(int64_t)raw;
    struct tm date;
    if (!localtime_r(&now, &date))
        return false;
    *year = date.tm_year;
    *month = date.tm_mon;
    *day = date.tm_mday;
    return true;
}

bool ff_vive_calendar_mktime(uint64_t year, uint64_t month, uint64_t day, uint64_t hour,
                             uint64_t minute, uint64_t second, uint64_t *result)
{
    struct tm date = { .tm_year = (int)year, .tm_mon = (int)month, .tm_mday = (int)day,
                       .tm_hour = (int)hour, .tm_min = (int)minute, .tm_sec = (int)second,
                       .tm_isdst = -1 };
    *result = mktime(&date);
    return true;
}

bool ff_vive_calendar_errno(uint64_t event)
{
    /* A no-conversion strtoll may set EINVAL. Ask the host only for that
       implementation-defined errno effect; Surface has already scanned the input. */
    if (event == 2) {
        char *end;
        (void)strtoll("", &end, 10);
    } else {
        errno = event ? ERANGE : 0;
    }
    return true;
}

char *av_small_strptime(const char *text, const char *format, struct tm *date)
{
    uint8_t fields[24];
    uint64_t end, changed;
    av_assert0(vive_avcal_strptime((const uint8_t *)text, strlen(text) + 1,
                                   (const uint8_t *)format, strlen(format) + 1,
                                   fields, sizeof(fields), &end, &changed));
    /* strptime publishes individual fields as each directive succeeds. */
    if (changed & 1)  date->tm_year = (int32_t)AV_RL32(fields);
    if (changed & 2)  date->tm_mon  = (int32_t)AV_RL32(fields + 4);
    if (changed & 4)  date->tm_mday = (int32_t)AV_RL32(fields + 8);
    if (changed & 8)  date->tm_hour = (int32_t)AV_RL32(fields + 12);
    if (changed & 16) date->tm_min  = (int32_t)AV_RL32(fields + 16);
    if (changed & 32) date->tm_sec  = (int32_t)AV_RL32(fields + 20);
    return end == UINT64_MAX ? NULL : (char *)text + end;
}

time_t av_timegm(struct tm *date)
{
    uint64_t epoch;
    av_assert0(vive_avcal_timegm(date->tm_year, date->tm_mon, date->tm_mday,
                                 date->tm_hour, date->tm_min, date->tm_sec, &epoch));
    return (time_t)(int64_t)epoch;
}

int av_parse_time(int64_t *out, const char *text, int duration)
{
    uint8_t fields[48];
    uint64_t code, value;
    av_assert0(vive_avcal_parse_time((const uint8_t *)text, strlen(text) + 1, fields,
                                     sizeof(fields), duration, &code, &value));
    *out = (int64_t)value;
    return code == 0 ? 0 : code == 2 ? AVERROR(ERANGE) : AVERROR(EINVAL);
}
