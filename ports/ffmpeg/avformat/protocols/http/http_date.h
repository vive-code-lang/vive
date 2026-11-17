/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>

static int parse_http_date(const char *text, struct tm *tm)
{
    uint8_t date[MAX_DATE_LEN];
    uint64_t start;
    return vive_url_http_date((const uint8_t *)text, strlen(text), date, sizeof(date), &start) &&
           av_small_strptime((char *)date + start, "%d%b%Y%H%M%S", tm) ? 0 : AVERROR(EINVAL);
}
