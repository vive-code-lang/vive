/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_SHINE_API_H
#define VIVE_MPA_SHINE_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_mpa_shine_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mpa_shine_encode(uint64_t writer, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_mpa_shine_close(uint64_t);
typedef bool ViveShineWord(uint64_t, uint64_t *);
ViveShineWord ff_vive_shine_defaults, ff_vive_shine_start, ff_vive_shine_frame_size, ff_vive_shine_data,
              ff_vive_shine_flush, ff_vive_shine_queue_add, ff_vive_shine_queue_count, ff_vive_shine_header;
bool ff_vive_shine_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_shine_queue_init(uint64_t, uint64_t);
bool ff_vive_shine_copy(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_shine_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_shine_move(uint64_t, uint64_t, uint64_t);
bool ff_vive_shine_queue_remove(uint64_t);
bool ff_vive_shine_log(uint64_t, uint64_t);
bool ff_vive_shine_queue_close(uint64_t);
bool ff_vive_shine_release(uint64_t);
#endif
