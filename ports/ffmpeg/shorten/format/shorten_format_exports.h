/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SHORTEN_FORMAT_EXPORTS_H
#define VIVE_SHORTEN_FORMAT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_shorten_probe(const uint8_t *data,size_t size,uint64_t *score);
#endif
