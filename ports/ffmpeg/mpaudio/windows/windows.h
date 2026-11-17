/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_WINDOWS_H
#define VIVE_MPA_WINDOWS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_mpa_windows_mdct(uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_mpa_windows_synthesis(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_mpa_windows_packed(const uint8_t *, size_t, uint8_t *, size_t);
#endif
