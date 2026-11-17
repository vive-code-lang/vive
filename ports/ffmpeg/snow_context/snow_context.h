/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SNOW_CONTEXT_H
#define VIVE_SNOW_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_sctx_bind(uint64_t job, uint64_t refs, uint64_t levels);
bool ff_vive_sctx_memory(uint64_t job, uint64_t slot, uint64_t count, uint64_t multiple, uint64_t release, uint64_t *ok);
bool ff_vive_sctx_frame_alloc(uint64_t job, uint64_t slot, uint64_t *ok);
bool ff_vive_sctx_frame_release(uint64_t job, uint64_t slot);
bool ff_vive_sctx_static(uint64_t job);
bool ff_vive_sctx_block_shape(uint64_t job, uint64_t w, uint64_t h);
bool ff_vive_sctx_frame_at(uint64_t job, uint64_t slot, uint64_t *frame);
bool ff_vive_sctx_set_frame(uint64_t job, uint64_t slot, uint64_t frame);
bool ff_vive_sctx_clear_pixels(uint64_t frame);
bool ff_vive_sctx_frame_bits(uint64_t frame, uint64_t *exists, uint64_t *key);
bool ff_vive_sctx_key_frame(uint64_t frame, uint64_t key);
bool ff_vive_sctx_ref_count(uint64_t job, uint64_t count);
bool ff_vive_sctx_missing(uint64_t job);
bool ff_vive_sctx_band_release(uint64_t job, uint64_t plane, uint64_t level, uint64_t orientation);
bool ff_vive_sctx_scratch(uint64_t job, uint64_t count, uint64_t *ok);
bool ff_vive_sctx_plane(uint64_t job, uint64_t plane, uint64_t w, uint64_t h);
bool ff_vive_sctx_subband(uint64_t job, uint64_t plane, uint64_t level, uint64_t orientation, uint64_t w, uint64_t h,
                          uint64_t stride, uint64_t line, uint64_t x, uint64_t y, uint64_t offset, uint64_t coeffs, uint64_t *ok);
bool ff_vive_sctx_reset_model(uint64_t job, uint64_t p, uint64_t level, uint64_t orientation);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_snow_reference_scales(uint8_t *, size_t, uint64_t count, uint64_t big);
bool vive_snow_initialize(uint64_t job, uint64_t w, uint64_t h, uint64_t frames, uint64_t nomem, uint64_t *status);
bool vive_snow_blocks(uint64_t job, uint64_t w, uint64_t h, uint64_t depth, uint64_t nomem, uint64_t *status);
bool vive_snow_prepare_references(uint64_t job, uint64_t refs, uint64_t current, uint64_t key, uint64_t invalid, uint64_t *status);
bool vive_snow_shutdown(uint64_t job, uint64_t frames, uint64_t planes, uint64_t levels);
bool vive_snow_seed_model(uint8_t *, size_t);
bool vive_snow_reset_models(uint64_t job, uint64_t levels);
bool vive_snow_subbands(uint64_t job, uint64_t w, uint64_t h, uint64_t stride, uint64_t allocated, uint64_t planes,
                        uint64_t levels, uint64_t hs, uint64_t vs, uint64_t nomem, uint64_t *status);
#endif
#endif
