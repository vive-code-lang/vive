/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_XPM_H
#define VIVE_XPM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_xpm_snapshot(const uint8_t *, size_t, uint8_t *, size_t);
bool vive_xpm_parameters(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_xpm_read_palette(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_xpm_read_row(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_xpm_writable(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t *, uint64_t *);
#endif
#ifdef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
static inline bool ff_xpm_snapshot(uint64_t, uint64_t *);
static inline bool ff_xpm_parameters(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
static inline bool ff_xpm_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xpm_log(uint64_t, uint64_t, uint64_t);
static inline bool ff_xpm_get_frame(uint64_t, uint64_t *);
static inline bool ff_xpm_get_palette(uint64_t, uint64_t, uint64_t *);
static inline bool ff_xpm_output(uint64_t, uint64_t, uint64_t);
static inline bool ff_xpm_read_palette(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xpm_read_row(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
static inline bool ff_xpm_discard_frame(uint64_t);
static inline bool ff_xpm_publish_frame(uint64_t);
static inline bool ff_xpm_free_palette(uint64_t);
static inline bool ff_xpm_free_text(uint64_t);
#endif
