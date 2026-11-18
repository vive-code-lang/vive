/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/dash.h"
#include "libavutil/log.h"

/* Observe the public writer's whole destination, including bytes left alone. */
int main(void)
{
    static const char * const templates[] = {
        "", "plain", "$", "$$", "$$$$", "x$$y", "$RepresentationID$",
        "$Number$", "$Bandwidth$", "$Time$", "$Time%09d$",
        "$Number%00d$/$Number%01d$/$Number%05d$/$Number%09d$",
        "$RepresentationID%02d$", "$Time%010d$", "$Time%d$", "$Time%0",
        "$Number%0xd$", "$Bandwidth%01d", "$bad$Number$",
        "ä-$RepresentationID$-$Number%03d$-$Bandwidth$-$Time%09d$.m4s"
    };
    static const int values[] = { 0, 1, -1, INT32_MIN, INT32_MAX };
    static const int64_t times[] = { 0, -75, INT64_MIN, INT64_MAX, 9876543210 };
    uint8_t buf[96];
    av_log_set_level(AV_LOG_QUIET);
    for (size_t i = 0; i < sizeof(templates)/sizeof(*templates); ++i)
        for (size_t j = 0; j < sizeof(times)/sizeof(*times); ++j)
            for (size_t size = 1; size <= sizeof(buf); ++size) {
                memset(buf, 0xa5, sizeof(buf));
                ff_dash_fill_tmpl_params((char *)buf, size, templates[i],
                                         values[j], values[j], values[j], times[j]);
                if (fwrite(buf, 1, sizeof(buf), stdout) != sizeof(buf))
                    return 1;
            }
    return 0;
}
