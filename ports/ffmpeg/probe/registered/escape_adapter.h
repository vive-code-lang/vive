/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFPROBE_VIVE_ESCAPING_H
#define FFPROBE_VIVE_ESCAPING_H
#include <vive_ffprobe.h>
#include "libavutil/avassert.h"
#include "libavutil/bprint.h"

/* AVTextFormat applies the selected string validation policy before calling
 * a formatter. Write the resulting bytes into its growable AVBPrint. */
static inline char *ff_vive_probe_escape(AVBPrint *out, const char *text, unsigned writer,
                                        unsigned escape, unsigned separator, unsigned field)
{
    const uint8_t *input = (const uint8_t *)text;
    const size_t size = strlen(text);
    uint8_t buffer[512];
    uint64_t at = 0, written, quoted = 0;
    if (writer == 2 && escape == 2) {
        av_assert0(vive_probe_quote(input, size, writer, escape, separator, &quoted));
        if (quoted) av_bprint_chars(out, '"', 1);
    }
    while (at < size) {
        av_assert0(vive_probe_escape_bytes(input, size, buffer, sizeof(buffer), at, writer,
                                          escape, separator, field, &at, &written));
        av_bprint_append_data(out, (const char *)buffer, written);
    }
    if (quoted) av_bprint_chars(out, '"', 1);
    return out->str;
}
#endif
