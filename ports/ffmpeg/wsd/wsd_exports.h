/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WSD_EXPORTS_H
#define VIVE_WSD_EXPORTS_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

bool ff_vive_wsd_stream(uint64_t, uint64_t *);
bool ff_vive_wsd_skip(uint64_t, uint64_t);
bool ff_vive_wsd_field(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wsd_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_wsd_timecode(uint64_t, uint64_t);
bool ff_vive_wsd_audio(uint64_t);
bool ff_vive_wsd_rate(uint64_t, uint64_t);
bool ff_vive_wsd_current_rate(uint64_t, uint64_t *);
bool ff_vive_wsd_dimensions(uint64_t, uint64_t, uint64_t);
bool ff_vive_wsd_layout(uint64_t, uint64_t);
bool ff_vive_wsd_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wsd_text_new(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wsd_text_read(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wsd_text_nonblank(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wsd_text_commit(uint64_t, uint64_t);
bool ff_vive_wsd_text_free(uint64_t);
bool vive_wsd_probe(const uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_wsd_text(uint8_t *p0, size_t n0, uint64_t x1, uint64_t *result);
bool vive_wsd_header(uint64_t x0, uint64_t x1, uint64_t *result);
#endif
