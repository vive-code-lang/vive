/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPEG4AUDIO_H
#define VIVE_MPEG4AUDIO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_m4a_config(const uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                     uint64_t,uint8_t *,size_t,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
#endif
