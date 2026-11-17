/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DASH_TEMPLATE_H
#define VIVE_DASH_TEMPLATE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_dash_warn_format(const uint8_t *, size_t);
bool vive_dash_template_fill(const uint8_t *, size_t, uint8_t *, size_t,
                             uint64_t, uint64_t, uint64_t, uint64_t);
#endif
