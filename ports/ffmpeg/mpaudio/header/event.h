/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_HEADER_EVENT_H
#define VIVE_MPA_HEADER_EVENT_H
#include <stdbool.h>
#include <stdint.h>

typedef void ViveMpaHeaderEvent(uint64_t fragment, uint64_t first, uint64_t second, uint64_t third);

static inline bool ff_vive_mpa_header_event(uint64_t writer, uint64_t fragment, uint64_t first,
                                            uint64_t second, uint64_t third)
{
    ((ViveMpaHeaderEvent *)(uintptr_t)writer)(fragment, first, second, third);
    return true;
}
#endif
