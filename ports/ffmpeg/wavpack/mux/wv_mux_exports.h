/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_MUX_EXPORTS_H
#define VIVE_WV_MUX_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_wv_mux_samples(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_wv_mux_packet(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_mux_trailer(uint64_t, uint64_t, uint64_t, uint8_t *, size_t);
bool ff_vive_wvm_count(uint64_t, uint64_t);
bool ff_vive_wvm_write(uint64_t, uint64_t);
bool ff_vive_wvm_patch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wvm_tell(uint64_t, uint64_t *);
bool ff_vive_wvm_seek(uint64_t, uint64_t);
bool ff_vive_wvm_tags(uint64_t);
#endif
