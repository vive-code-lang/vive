/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <subtitle_scan_status.h>
#ifdef VIVE_SUBTITLE_CLOCK_LOCAL
#include VIVE_SUBTITLE_CLOCK_LOCAL
#else
#include <subtitle_clock.h>
#endif

#ifdef VIVE_CLOCK_REALTEXT
static int realtext_probe(const AVProbeData *p)
{
    static const uint8_t window[] = "<window";
    char buf[sizeof(window) - 1];
    FFTextReader tr;
    uint64_t score;
    ff_text_init_buf(&tr, p->buf, p->buf_size);
    ff_text_read(&tr, buf, sizeof(buf));
    return vive_realtext_detect((uint8_t *)buf, sizeof(buf), window, sizeof(window) - 1, &score) ? score : 0;
}

static int64_t realtext_read_clock(const char *s, size_t size)
{
    uint64_t value, effect;
    if (!vive_realtext_clock((const uint8_t *)s, size, ULONG_MAX, &value, &effect))
        return 0;
    subtitle_scan_status(effect);
    return (int64_t)value;
}
#include <realtext_input.h>
#else
static int subviewer_probe(const AVProbeData *p)
{
    static const uint8_t info[] = "[INFORMATION]";
    uint64_t score, effect;
    if (!vive_subviewer_detect(p->buf, p->buf_size, info, sizeof(info) - 1, ULONG_MAX, &score, &effect))
        return 0;
    subtitle_scan_status(effect);
    return score;
}

#include <subviewer_input.h>
#endif
