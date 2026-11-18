/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_http.h>
int ff_http_averror(int status, int fallback)
{
    uint64_t error;
    return vive_url_http_error(status, fallback, &error) ? (int)error : AVERROR_BUG;
}
