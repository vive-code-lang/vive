/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vive_dash_template.h"

bool ff_vive_dash_warn_format(const uint8_t *suffix, size_t size)
{
    av_log(NULL, AV_LOG_WARNING, "Failed to parse format-tag beginning with %.*s. Expected either a "
           "closing '$' character or a format-string like '%%0[width]d', "
           "where width must be a single digit\n", (int)size, (const char *)suffix);
    return true;
}

void ff_dash_fill_tmpl_params(char *dst, size_t size, const char *template,
                              int rep_id, int number, int bit_rate, int64_t time)
{
    av_assert0(vive_dash_template_fill((const uint8_t *)template, strlen(template),
                                      (uint8_t *)dst, size, rep_id, number, bit_rate, time));
}
