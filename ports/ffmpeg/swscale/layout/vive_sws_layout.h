/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_LAYOUT_H
#define VIVE_SWS_LAYOUT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_sws_repack_rows(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_pack_rgb10(const uint8_t *, size_t, const uint8_t *, size_t,
                         const uint8_t *, size_t, uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t);
bool vive_sws_half_chroma(const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_chroma_alias(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_swap_rows(const uint8_t *, size_t, uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_swap_shared(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_sws_load_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_sws_store_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_sws_ordered_layout(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
