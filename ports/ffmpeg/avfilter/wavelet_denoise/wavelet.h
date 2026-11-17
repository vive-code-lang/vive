/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVELET_DENOISE_H
#define VIVE_WAVELET_DENOISE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_afwtdn_activate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afwtdn_add(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_afwtdn_channel(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);
bool vive_afwtdn_coefficients(uint8_t *, size_t, uint64_t, uint64_t);
bool vive_afwtdn_command(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afwtdn_config(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_afwtdn_down(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t, const uint8_t *,
                      size_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_afwtdn_down_inplace(uint8_t *, size_t, uint8_t *, size_t, const uint8_t *, size_t,
                              const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t);
bool vive_afwtdn_measure(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                         uint64_t *, uint64_t *);
bool vive_afwtdn_release(uint64_t, uint64_t, uint64_t);
bool vive_afwtdn_shrink(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_afwtdn_up(const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t,
                    const uint8_t *, size_t, const uint8_t *, size_t, uint8_t *, size_t, uint8_t *,
                    size_t, uint64_t, uint64_t, uint64_t);

bool vwt_ack(uint64_t, uint64_t *, uint64_t *);
bool vwt_add(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_apply_level(uint64_t, uint64_t, uint64_t);
bool vwt_audio(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vwt_back(uint64_t, uint64_t *);
bool vwt_channel_limits(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_channel_storage(uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_channels(uint64_t, uint64_t);
bool vwt_clear(uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_consume(uint64_t, uint64_t, uint64_t *);
bool vwt_copy(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_copy_input(uint64_t, uint64_t);
bool vwt_dimensions(uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_down(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_drop_channel(uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_drop_channels(uint64_t);
bool vwt_drop_frame(uint64_t, uint64_t);
bool vwt_finish(uint64_t, uint64_t);
bool vwt_forward_status(uint64_t, uint64_t *);
bool vwt_forward_wanted(uint64_t, uint64_t *);
bool vwt_frame_storage(uint64_t, uint64_t, uint64_t);
bool vwt_free(uint64_t, uint64_t);
bool vwt_get_frame(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vwt_level(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vwt_promote(uint64_t);
bool vwt_props(uint64_t, uint64_t, uint64_t);
bool vwt_pts(uint64_t, uint64_t);
bool vwt_rescale(uint64_t, uint64_t, uint64_t *);
bool vwt_resize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_samples(uint64_t, uint64_t);
bool vwt_send(uint64_t, uint64_t *);
bool vwt_set_eof(uint64_t);
bool vwt_shift(uint64_t, uint64_t, uint64_t);
bool vwt_slice(uint64_t);
bool vwt_state(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_up(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vwt_work(uint64_t, uint64_t, uint64_t);
#endif
