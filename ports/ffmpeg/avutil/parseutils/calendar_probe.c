/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stdint.h>
#include <time.h>
#include "libavutil/parseutils.h"

static int64_t clock_value;
int64_t ff_calendar_test_clock(void) { return clock_value; }

void probe_strptime(const char *text, const char *fmt, int32_t *out)
{
    struct tm tm = { .tm_year = -44, .tm_mon = 82, .tm_mday = -17, .tm_hour = 66,
                     .tm_min = -23, .tm_sec = 71, .tm_wday = 17, .tm_yday = 77, .tm_isdst = -6 };
    char *tail = av_small_strptime(text, fmt, &tm);
    int32_t fields[] = { tail ? (int32_t)(tail - text) : -1, tm.tm_year, tm.tm_mon, tm.tm_mday,
                         tm.tm_hour, tm.tm_min, tm.tm_sec, tm.tm_wday, tm.tm_yday, tm.tm_isdst };
    for (size_t i = 0; i < sizeof(fields) / sizeof(*fields); ++i)
        out[i] = fields[i];
}

int64_t probe_timegm(const int32_t *args)
{
    struct tm dt = { .tm_year = args[0], .tm_mon = args[1], .tm_mday = args[2], .tm_hour = args[3],
                     .tm_min = args[4], .tm_sec = args[5] };
    return av_timegm(&dt);
}

void probe_time(const char *text, int duration, int64_t now, int64_t *out)
{
    int64_t parsed = 123456789;
    clock_value = now;
    errno = EDOM;
    out[0] = av_parse_time(&parsed, text, duration);
    out[1] = parsed;
    out[2] = errno;
}
