/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_GEOMETRY_H
#define VIVE_AVCODEC_GEOMETRY_H
#include <stdbool.h>
#include <stdint.h>

bool vive_cg_align(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cg_dimensions(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cg_sar(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_cg_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_cg_rules(uint64_t addr, uint64_t *family, uint64_t *block, uint64_t *flags,
                      uint64_t *chroma_x, uint64_t *chroma_y);
bool ff_vive_cg_flags(uint64_t addr, uint64_t *flags, uint64_t *lowres);
bool ff_vive_cg_read(uint64_t addr, uint64_t *value);
bool ff_vive_cg_write(uint64_t addr, uint64_t value);
bool ff_vive_cg_line_slot(uint64_t addr, uint64_t i, uint64_t *out);
bool ff_vive_cg_stride(uint64_t *bytes);
bool ff_vive_cg_check_size(uint64_t addr, uint64_t w, uint64_t h, uint64_t *status);
bool ff_vive_cg_dimensions(uint64_t addr, uint64_t w, uint64_t h, uint64_t dw, uint64_t dh);
bool ff_vive_cg_validate_sar(uint64_t addr, uint64_t num, uint64_t den, uint64_t *status);
bool ff_vive_cg_log_sar(uint64_t addr, uint64_t num, uint64_t den);
bool ff_vive_cg_store_sar(uint64_t addr, uint64_t num, uint64_t den);
bool ff_vive_cg_sample_size(uint64_t f, uint64_t channels, uint64_t fmt, uint64_t align, uint64_t *needed);
bool ff_vive_cg_planar(uint64_t fmt, uint64_t *yes);
bool ff_vive_cg_fixed(uint64_t *n);
bool ff_vive_cg_new_table(uint64_t f, uint64_t n, uint64_t *table);
bool ff_vive_cg_inline(uint64_t f);
bool ff_vive_cg_samples(uint64_t f, uint64_t ch, uint64_t fmt, uint64_t data, uint64_t align, uint64_t *status);
bool ff_vive_cg_external(uint64_t f, uint64_t *yes);
bool ff_vive_cg_free_table(uint64_t f);
bool ff_vive_cg_copy_view(uint64_t f, uint64_t i);
bool ff_vive_cg_error(uint64_t invalid, uint64_t *status);

/* Host projections used by the checked workers. */
bool ff_vive_cg_check_size(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_copy_view(uint64_t, uint64_t);
bool ff_vive_cg_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cg_error(uint64_t, uint64_t *);
bool ff_vive_cg_external(uint64_t, uint64_t *);
bool ff_vive_cg_fixed(uint64_t *);
bool ff_vive_cg_flags(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cg_free_table(uint64_t);
bool ff_vive_cg_inline(uint64_t);
bool ff_vive_cg_line_slot(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_log_sar(uint64_t, uint64_t, uint64_t);
bool ff_vive_cg_new_table(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_planar(uint64_t, uint64_t *);
bool ff_vive_cg_read(uint64_t, uint64_t *);
bool ff_vive_cg_rules(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cg_sample_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_samples(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_store_sar(uint64_t, uint64_t, uint64_t);
bool ff_vive_cg_stride(uint64_t *);
bool ff_vive_cg_validate_sar(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_cg_write(uint64_t, uint64_t);
#endif
