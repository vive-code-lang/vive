/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_J2K_GEOMETRY_H
#define VIVE_J2K_GEOMETRY_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_jg_new_tree(uint64_t count, uint64_t *handle);
bool ff_vive_jg_link(uint64_t tree, uint64_t child, uint64_t parent);
bool ff_vive_jg_clear_tag(uint64_t tree, uint64_t node, uint64_t value);
bool ff_vive_jg_wavelet(uint64_t context, uint64_t levels, uint64_t transform, uint64_t *status);
bool ff_vive_jg_image(uint64_t context, uint64_t width, uint64_t height, uint64_t *status);
bool ff_vive_jg_diagnostic(uint64_t context, uint64_t code);
bool ff_vive_jg_bounds(uint64_t context, uint64_t original, uint64_t *x0, uint64_t *x1, uint64_t *y0, uint64_t *y1);
bool ff_vive_jg_samples(uint64_t context, uint64_t floating, uint64_t count, uint64_t *allocated);
bool ff_vive_jg_resolutions(uint64_t context, uint64_t count, uint64_t *allocated);
bool ff_vive_jg_coding(uint64_t context, uint64_t *block_x, uint64_t *block_y, uint64_t *layers, uint64_t *qstyle);
bool ff_vive_jg_precinct_logs(uint64_t context, uint64_t level, uint64_t *log_x, uint64_t *log_y);
bool ff_vive_jg_level(uint64_t context, uint64_t level, uint64_t bands, uint64_t log_x, uint64_t log_y, uint64_t nx, uint64_t ny, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *handle);
bool ff_vive_jg_quant(uint64_t context, uint64_t global, uint64_t *exponent, uint64_t *mantissa);
bool ff_vive_jg_band(uint64_t level, uint64_t index, uint64_t block_x, uint64_t block_y, uint64_t steps, uint64_t fixed, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *handle);
bool ff_vive_jg_precincts(uint64_t band, uint64_t count, uint64_t *allocated);
bool ff_vive_jg_precinct(uint64_t band, uint64_t index, uint64_t nx, uint64_t ny, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *handle);
bool ff_vive_jg_tags(uint64_t precinct, uint64_t inclusion, uint64_t tree);
bool ff_vive_jg_blocks(uint64_t precinct, uint64_t count, uint64_t *allocated);
bool ff_vive_jg_block(uint64_t precinct, uint64_t index, uint64_t x0, uint64_t x1, uint64_t y0, uint64_t y1, uint64_t *handle);
bool ff_vive_jg_layers(uint64_t block, uint64_t count, uint64_t *allocated);
bool ff_vive_jg_existing_level(uint64_t comp, uint64_t index, uint64_t *level, uint64_t *bands, uint64_t *count);
bool ff_vive_jg_existing_band(uint64_t level, uint64_t index, uint64_t *band, uint64_t *precincts);
bool ff_vive_jg_existing_precinct(uint64_t precincts, uint64_t index, uint64_t *precinct, uint64_t *width, uint64_t *height, uint64_t *zero, uint64_t *incl, uint64_t *blocks);
bool ff_vive_jg_reset_block(uint64_t blocks, uint64_t index);
bool ff_vive_jg_free_tags(uint64_t precinct);
bool ff_vive_jg_free_block(uint64_t blocks, uint64_t index);
bool ff_vive_jg_free_blocks(uint64_t precinct);
bool ff_vive_jg_free_precincts(uint64_t band);
bool ff_vive_jg_free_bands(uint64_t level);
bool ff_vive_jg_free_component(uint64_t comp);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_j2k_context_tables(uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t);
bool vive_j2k_lookup_significance(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_j2k_lookup_sign(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_j2k_refinement_context(uint64_t, uint64_t *);
bool vive_j2k_termination(uint64_t, uint64_t, uint64_t *);
bool vive_j2k_set_significant(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_j2k_ceil_div(uint64_t, uint64_t, uint64_t *);
bool vive_j2k_ceil_shift(uint64_t, uint64_t, uint64_t *);
bool vive_j2k_clear_tree(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_j2k_component(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_j2k_component_finish(uint64_t, uint64_t, uint64_t);
#endif
#endif
