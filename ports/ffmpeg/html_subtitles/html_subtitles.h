/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HTML_SUBTITLES_H
#define VIVE_HTML_SUBTITLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct AVBPrint;
typedef struct {
    void *log;
    struct AVBPrint *out;
    const uint8_t *text;
    size_t proved;
    uint8_t *tag;
    uint8_t *fonts;
} HTMLService;

bool vive_html_convert(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_html_restore(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_vive_html_peek(uint64_t job, uint64_t at, uint64_t *value)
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
void av_bprint_chars(struct AVBPrint *, char, unsigned);
static inline bool ff_vive_html_character(uint64_t job, uint64_t value)
{
    HTMLService *s = (void *)(uintptr_t)job;
    av_bprint_chars(s->out, value, 1);
    return true;
}
bool ff_vive_html_output(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_html_color(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t *);
bool ff_vive_html_available(uint64_t, uint64_t *);
bool ff_vive_html_out_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_html_shorten(uint64_t, uint64_t);
bool ff_vive_html_scan_state(uint64_t);
#endif
