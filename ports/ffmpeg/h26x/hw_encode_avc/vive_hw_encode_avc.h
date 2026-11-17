/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_HW_ENCODE_AVC_H
#define VIVE_HW_ENCODE_AVC_H
#include <stdbool.h>
#include <stdint.h>

bool ff_hwa_chroma(uint64_t job, uint64_t *components, uint64_t *hs, uint64_t *vs, uint64_t *depth);
bool ff_hwa_profile(uint64_t job, uint64_t *id, uint64_t *known, uint64_t *level, uint64_t *gop,
    uint64_t *bdepth, uint64_t *b_per_p);
bool ff_hwa_dimensions(uint64_t job, uint64_t *cols, uint64_t *rows, uint64_t *width,
    uint64_t *height);
bool ff_hwa_rates(uint64_t job, uint64_t *fnumer, uint64_t *fden, uint64_t *tnumer, uint64_t *tden);
bool ff_hwa_aspect(uint64_t job, uint64_t *numerator, uint64_t *denominator);
bool ff_hwa_colour(uint64_t job, uint64_t *range, uint64_t *primaries, uint64_t *transfer,
    uint64_t *matrix, uint64_t *location);
bool ff_hwa_encoding(uint64_t job, uint64_t *flags, uint64_t *rate, uint64_t *buffer,
    uint64_t *fullness, uint64_t *cabac, uint64_t *qp);
bool ff_hwa_guess_level(uint64_t profile, uint64_t bitrate, uint64_t fps, uint64_t width,
    uint64_t height, uint64_t dpb, uint64_t *descriptor, uint64_t *idc, uint64_t *constraint3);
bool ff_hwa_found_level(uint64_t job, uint64_t descriptor);
bool ff_hwa_level_overflow(uint64_t job);
bool ff_hwa_write_profile(uint64_t job, uint64_t profile, uint64_t level, uint64_t c1, uint64_t c3,
    uint64_t c4, uint64_t c5, uint64_t dpb);
bool ff_hwa_write_sequence(uint64_t job, uint64_t reference, uint64_t nal, uint64_t chroma,
    uint64_t depth, uint64_t frame_bits, uint64_t poc_type, uint64_t poc_bits, uint64_t cols,
    uint64_t rows, uint64_t progressive, uint64_t direct);
bool ff_hwa_write_crop(uint64_t job, uint64_t present, uint64_t right, uint64_t bottom);
bool ff_hwa_write_aspect(uint64_t job, uint64_t present, uint64_t idc, uint64_t width,
    uint64_t height);
bool ff_hwa_write_colour(uint64_t job, uint64_t present, uint64_t format, uint64_t full,
    uint64_t description, uint64_t signal, uint64_t primaries, uint64_t transfer, uint64_t matrix);
bool ff_hwa_write_location(uint64_t job, uint64_t present, uint64_t location);
bool ff_hwa_write_clock(uint64_t job, uint64_t present, uint64_t units, uint64_t scale,
    uint64_t fixed);
bool ff_hwa_write_hrd(uint64_t job, uint64_t present, uint64_t rate_scale, uint64_t rate_value,
    uint64_t size_scale, uint64_t size_value, uint64_t initial_length, uint64_t removal_length,
    uint64_t output_length);
bool ff_hwa_write_period(uint64_t job, uint64_t sps, uint64_t delay, uint64_t offset);
bool ff_hwa_write_low_delay(uint64_t job, uint64_t low_delay);
bool ff_hwa_write_restrictions(uint64_t job, uint64_t present, uint64_t mv, uint64_t horizontal,
    uint64_t vertical, uint64_t reorder, uint64_t buffering);
bool ff_hwa_write_picture(uint64_t job, uint64_t reference, uint64_t nal, uint64_t entropy,
    uint64_t qp_delta, uint64_t extension, uint64_t transform);
bool vive_hwa_parameters(uint64_t job, uint64_t *status);
bool vive_hwa_hrd_quantize(uint64_t value, uint64_t base, uint64_t *scale, uint64_t *encoded);
#endif
