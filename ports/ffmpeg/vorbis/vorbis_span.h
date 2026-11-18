/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VORBIS_SPAN_H
#define VIVE_VORBIS_SPAN_H
#include <stddef.h>
#include <stdint.h>

#define VORBIS_READ(p, count)  (const uint8_t *)(p), ((size_t)(count) * sizeof(*(p)))
#define VORBIS_WRITE(p, count) (uint8_t *)(p), ((size_t)(count) * sizeof(*(p)))
#endif
