/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TTA_MUX_EXPORTS_H
#define TTA_MUX_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tta_mux_close(uint64_t x0, uint64_t *result);
bool vive_tta_mux_header(uint64_t x0, const uint8_t *p1, size_t n1, uint64_t x2, uint64_t x3, uint64_t x4, uint8_t *p5, size_t n5, uint64_t x6, uint64_t *result);
bool vive_tta_mux_init(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_tta_mux_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t x5, uint64_t x6, uint64_t *result0, uint64_t *result1, uint64_t *result2);
bool vive_tta_mux_trailer(uint64_t x0, uint64_t x1, uint64_t *result);
bool ff_vive_ttam_begin_output(uint64_t);
bool ff_vive_ttam_emit_packet(uint64_t);
bool ff_vive_ttam_flush_table(uint64_t);
bool ff_vive_ttam_output_crc(uint64_t, uint64_t *);
bool ff_vive_ttam_output_word(uint64_t, uint64_t);
bool ff_vive_ttam_queue_put(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_ttam_table_crc(uint64_t, uint64_t *);
bool ff_vive_ttam_table_drop(uint64_t);
bool ff_vive_ttam_table_open(uint64_t, uint64_t *);
bool ff_vive_ttam_table_word(uint64_t, uint64_t);
bool ff_vive_ttam_tags(uint64_t);
bool ff_vive_ttam_take_packet(uint64_t, uint64_t *);
bool ff_vive_ttam_unref_packet(uint64_t);
#endif
