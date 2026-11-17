/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVUTIL_CALENDAR_H
#define VIVE_AVUTIL_CALENDAR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_avcal_strptime(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_avcal_timegm(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_avcal_parse_time(const uint8_t *, size_t, uint8_t *, size_t, uint64_t,
                           uint64_t *, uint64_t *);
bool ff_vive_calendar_now(uint64_t *);
bool ff_vive_calendar_local_day(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_calendar_mktime(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_calendar_errno(uint64_t);
#endif
