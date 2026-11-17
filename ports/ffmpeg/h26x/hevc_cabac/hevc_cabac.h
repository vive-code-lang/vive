/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HEVC_CABAC_H
#define VIVE_HEVC_CABAC_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool ff_vive_hevc_entry_start(uint64_t job, uint64_t *status);
bool ff_vive_hevc_entry_restart(uint64_t job, uint64_t *status);
bool ff_vive_hevc_entry_end(uint64_t job);
bool ff_vive_hevc_entry_tile(uint64_t job, uint64_t *changed);
bool ff_vive_hevc_entry_initial(uint64_t job);
bool ff_vive_hevc_entry_restore(uint64_t job);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_hevc_context_copy(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t persistent);
bool vive_hevc_context_save(const uint8_t *, size_t, const uint8_t *, size_t,
                            uint8_t *, size_t, uint8_t *, size_t, uint64_t addr,
                            uint64_t width, uint64_t sync, uint64_t persistent);
bool vive_hevc_slice_entry(uint64_t job, uint64_t address, uint64_t first, uint64_t width,
                           uint64_t dependent, uint64_t first_picture, uint64_t tiles,
                           uint64_t sync, uint64_t wave, uint64_t *status);
bool vive_h26x_start(const uint8_t *, size_t, uint64_t odd,
                     uint64_t *low, uint64_t *used, uint64_t *valid);
bool vive_h26x_vvc_decision(const uint8_t *, size_t, uint64_t low, uint64_t range,
                            uint64_t state0, uint64_t state1, uint64_t shift0, uint64_t shift1,
                            uint64_t end, uint64_t unchecked, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_h26x_skip(uint64_t low, uint64_t offset, uint64_t end, uint64_t count,
                    uint64_t *address, uint64_t *restart);
bool vive_h26x_decision(const uint8_t *, size_t, uint64_t low, uint64_t range,
                        uint64_t state, uint64_t end, uint64_t unchecked,
                        uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_h26x_bypass_field(const uint8_t *, size_t, uint64_t low, uint64_t range,
                            uint64_t width, uint64_t end, uint64_t unchecked,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_h26x_bypass_sign(const uint8_t *, size_t, uint64_t low, uint64_t range,
                           uint64_t one_value, uint64_t end, uint64_t unchecked,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_h26x_bypass_unary(const uint8_t *, size_t, uint64_t low, uint64_t range,
                            uint64_t limit, uint64_t end, uint64_t unchecked,
                            uint64_t *, uint64_t *, uint64_t *);
bool vive_h26x_terminate(const uint8_t *, size_t, uint64_t low, uint64_t range,
                         uint64_t offset, uint64_t end, uint64_t unchecked,
                         uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_probability_init(uint8_t *, size_t, uint8_t *, size_t, uint64_t slice_type,
                                uint64_t flag, uint64_t quantizer);
bool vive_hevc_unary_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                            uint64_t range, uint64_t base, uint64_t limit, uint64_t contexts,
                            uint64_t ceiling, uint64_t end, uint64_t unchecked,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_transform_flag(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low, uint64_t range,
                              uint64_t base, uint64_t kind, uint64_t level, uint64_t plane,
                              uint64_t end, uint64_t unchecked, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_rescale_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low, uint64_t range,
                              uint64_t base, uint64_t component, uint64_t sign, uint64_t limit,
                              uint64_t end, uint64_t unchecked, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_optional_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                               uint64_t range, uint64_t base, uint64_t width, uint64_t absent,
                               uint64_t bias, uint64_t end, uint64_t unchecked,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_partition_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                                uint64_t range, uint64_t base, uint64_t small, uint64_t log_size,
                                uint64_t intra, uint64_t amp, uint64_t end, uint64_t unchecked,
                                uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_grid_syntax(const uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                           uint64_t low, uint64_t range, uint64_t base, uint64_t x, uint64_t y,
                           uint64_t within_x, uint64_t within_y, uint64_t unit_log, uint64_t mask,
                           uint64_t width, uint64_t left, uint64_t above, uint64_t threshold,
                           uint64_t end, uint64_t unchecked,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_inter_direction(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                               uint64_t range, uint64_t base, uint64_t width, uint64_t height,
                               uint64_t depth, uint64_t end, uint64_t unchecked,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_qp_delta_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                               uint64_t range, uint64_t base, uint64_t end, uint64_t unchecked,
                               uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_hevc_mvd_syntax(const uint8_t *, size_t, uint8_t *, size_t, uint64_t low,
                          uint64_t range, uint64_t greater0, uint64_t greater1,
                          uint64_t end, uint64_t unchecked,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
#endif
