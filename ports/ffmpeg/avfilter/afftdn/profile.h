/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AFFTDN_PROFILE_H
#define VIVE_AFFTDN_PROFILE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define VAP_INPUT(name) const uint8_t *name, size_t name##_size
#define VAP_OUTPUT(name) uint8_t *name, size_t name##_size

bool vive_afftdn_profile_setup(VAP_OUTPUT(bands), VAP_OUTPUT(edges), VAP_OUTPUT(a),
                               VAP_OUTPUT(b), VAP_OUTPUT(c), uint64_t length, uint64_t rate,
                               uint64_t big, uint64_t *count);
bool vive_afftdn_profile_channel(VAP_INPUT(bands), VAP_OUTPUT(noise), uint64_t kind,
                                 uint64_t host, uint64_t big, uint64_t *valid);
bool vive_afftdn_profile_parameters(VAP_INPUT(bands), VAP_INPUT(noise), VAP_INPUT(a),
                                    VAP_INPUT(b), VAP_OUTPUT(vector), VAP_OUTPUT(auto_var),
                                    VAP_OUTPUT(relative), VAP_OUTPUT(absolute),
                                    VAP_OUTPUT(minimum), VAP_OUTPUT(state), uint64_t length,
                                    uint64_t rate, uint64_t floor, uint64_t track,
                                    uint64_t update, uint64_t update_auto, uint64_t big);
bool vive_afftdn_sample_reset(VAP_OUTPUT(weights), VAP_OUTPUT(re), VAP_OUTPUT(im),
                              VAP_OUTPUT(variance), uint64_t big);
bool vive_afftdn_sample_window(VAP_INPUT(src), VAP_INPUT(window), VAP_OUTPUT(dst),
                               uint64_t count, uint64_t padded, uint64_t single, uint64_t big);
bool vive_afftdn_sample_accumulate(VAP_INPUT(spectrum), VAP_INPUT(edges), VAP_OUTPUT(weights),
                                   VAP_OUTPUT(re), VAP_OUTPUT(im), VAP_OUTPUT(variance),
                                   uint64_t length, uint64_t floor, uint64_t single, uint64_t big);
bool vive_afftdn_sample_finish(VAP_INPUT(a), VAP_INPUT(b), VAP_INPUT(c), VAP_INPUT(weights),
                               VAP_OUTPUT(re), VAP_OUTPUT(im), VAP_OUTPUT(variance),
                               VAP_OUTPUT(auto_var), VAP_OUTPUT(sample), VAP_OUTPUT(vector),
                               VAP_OUTPUT(noise), uint64_t count, uint64_t floor,
                               uint64_t host, uint64_t big);

bool vap_custom_start(uint64_t host, uint64_t *present);
bool vap_custom_next(uint64_t host, uint64_t *found, uint64_t *bits);
bool vap_custom_done(uint64_t host);
bool vap_profile_log(uint64_t host, uint64_t mode, uint64_t bits);

#undef VAP_INPUT
#undef VAP_OUTPUT
#endif
