/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_QT_WAVE_H
#define VIVE_QT_WAVE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_qt_wave_read(const uint8_t *, size_t, uint64_t codec, uint64_t host_big, uint64_t size,
                       uint64_t stream, uint64_t *action);
bool vive_qt_enda_read(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t codec,
                       uint64_t host_big, uint64_t *value, uint64_t *target);
bool vive_qt_wave_write(uint8_t *, size_t, const uint8_t *, size_t, uint64_t codec,
                        uint64_t host_big, uint64_t tag, uint64_t *used);
#endif
