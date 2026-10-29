/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HTML_SUBTITLES_H
#define VIVE_HTML_SUBTITLES_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_html_convert(uint64_t, uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_html_restore(const uint8_t *, size_t, const uint8_t *, size_t,
                       uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_html_peek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_html_character(uint64_t, uint64_t);
bool ff_vive_html_output(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_html_color(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_html_available(uint64_t, uint64_t *);
bool ff_vive_html_out_byte(uint64_t, uint64_t, uint64_t *);
bool ff_vive_html_shorten(uint64_t, uint64_t);
bool ff_vive_html_scan_state(uint64_t);
#endif
