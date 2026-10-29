/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <html_subtitles.h>

typedef struct {
    void *log;
    AVBPrint *out;
    const uint8_t *text;
    size_t proved;
    uint8_t *tag;
    uint8_t *fonts;
} HTMLService;

/* FFmpeg supplies a live C string. Extend the known prefix only as a checked
 * token requests a byte. A blank line can finish a cue before its first NUL. */
bool ff_vive_html_peek(uint64_t job, uint64_t at, uint64_t *value)
{
    HTMLService *s = (void *)(uintptr_t)job;
    while (at > s->proved) {
        if (!s->text[s->proved]) { *value = 0; return true; }
        s->proved++;
    }
    *value = s->text[at];
    if (at == s->proved && *value)
        s->proved++;
    return true;
}

bool ff_vive_html_character(uint64_t job, uint64_t value)
{
    HTMLService *s = (void *)(uintptr_t)job;
    av_bprint_chars(s->out, value, 1);
    return true;
}

/* Preserve FFmpeg's public log format string and its native BPrint formatting. */
bool ff_vive_html_output(uint64_t job, uint64_t kind, uint64_t value,
                         uint64_t offset)
{
    HTMLService *s = (void *)(uintptr_t)job;
    switch (kind) {
    case 1: av_bprintf(s->out, "\\N"); break;
    case 2: av_bprintf(s->out, "{\\fs%u}", (unsigned)value); break;
    case 3: av_bprintf(s->out, "{\\fs}"); break;
    case 4: av_bprintf(s->out, "{\\c&H%"PRIX32"&}", (uint32_t)value); break;
    case 5: av_bprintf(s->out, "{\\c}"); break;
    case 6: av_bprintf(s->out, "{\\fn%s}", (const char *)s->fonts + offset); break;
    case 7: av_bprintf(s->out, "{\\fn}"); break;
    case 8: av_bprintf(s->out, "{\\fs%d}", (int32_t)value); break;
    case 9: av_bprintf(s->out, "{\\%c%d}", (int)(value & 255), !(value >> 8)); break;
    case 10: av_log(s->log, AV_LOG_WARNING, "Unrecognized tag %s\n", (const char *)s->tag + offset); break;
    }
    return true;
}

bool ff_vive_html_color(uint64_t job, uint64_t at, uint64_t n, uint64_t *rgb)
{
    HTMLService *s = (void *)(uintptr_t)job;
    uint8_t rgba[4];
    if (av_parse_color(rgba, (const char *)s->tag + at, n, s->log) < 0)
        return false;
    *rgb = rgba[0] | rgba[1] << 8 | rgba[2] << 16;
    return true;
}

bool ff_vive_html_available(uint64_t job, uint64_t *used)
{
    HTMLService *s = (void *)(uintptr_t)job;
    *used = s->out->len;
    return av_bprint_is_complete(s->out);
}

bool ff_vive_html_out_byte(uint64_t job, uint64_t at, uint64_t *value)
{
    HTMLService *s = (void *)(uintptr_t)job;
    *value = (uint8_t)s->out->str[at];
    return true;
}

bool ff_vive_html_shorten(uint64_t job, uint64_t at)
{
    HTMLService *s = (void *)(uintptr_t)job;
    s->out->str[at] = 0;
    s->out->len = at;
    return true;
}

bool ff_vive_html_scan_state(uint64_t state)
{
    if (state == 1) errno = 0;
    if (state == 2) errno = ERANGE;
    return true;
}

int ff_htmlmarkup_to_ass(void *log_ctx, AVBPrint *dst, const char *in)
{
    uint8_t tag[128], fonts[16 * 136];
    HTMLService s = { log_ctx, dst, (const uint8_t *)in, 0, tag, fonts };
    return vive_html_convert((uintptr_t)&s, tag, sizeof(tag), fonts, sizeof(fonts), ULONG_MAX)
           ? 0 : AVERROR(ENOMEM);
}
