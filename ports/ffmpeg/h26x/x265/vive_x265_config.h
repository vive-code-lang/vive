/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_X265_CONFIG_H
#define VIVE_X265_CONFIG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_x265_config_init(uint64_t job, uint64_t *status);
bool vive_x265_header_bytes(const uint8_t *nal, size_t size, uint8_t *dst, size_t padded);

bool ff_vx265_errors(uint64_t job, uint64_t *invalid, uint64_t *data, uint64_t *nomem,
                    uint64_t *bug, uint64_t *unsupported, uint64_t *bad_name, uint64_t *bad_value);
bool ff_vx265_descriptor(uint64_t job, uint64_t *depth, uint64_t *cw, uint64_t *ch,
                         uint64_t *components, uint64_t *rgb, uint64_t *alpha, uint64_t *format,
                         uint64_t *j420, uint64_t *j422, uint64_t *j444);
bool ff_vx265_bind_api(uint64_t job, uint64_t depth, uint64_t *found);
bool ff_vx265_allocate_params(uint64_t job, uint64_t *found);
bool ff_vx265_apply_preset(uint64_t job, uint64_t *rc);
bool ff_vx265_library_build(uint64_t job, uint64_t *build);
bool ff_vx265_video(uint64_t job, uint64_t *w, uint64_t *h, uint64_t *workers, uint64_t *flags,
                    uint64_t *fn, uint64_t *fd, uint64_t *tn, uint64_t *td);
bool ff_vx265_get_verbosity(uint64_t job, uint64_t *base, uint64_t *offset);
bool ff_vx265_set_video(uint64_t job, uint64_t w, uint64_t h, uint64_t workers, uint64_t n,
                        uint64_t d, uint64_t psnr, uint64_t open_gop, uint64_t log);
bool ff_vx265_set_ctu(uint64_t job, uint64_t size);
bool ff_vx265_color(uint64_t job, uint64_t *range, uint64_t *pri, uint64_t *trc,
                    uint64_t *matrix, uint64_t *location);
bool ff_vx265_signal_range(uint64_t job, uint64_t full);
bool ff_vx265_color_description(uint64_t job, uint64_t pri, uint64_t trc, uint64_t matrix);
bool ff_vx265_preferred_transfer(uint64_t job, uint64_t trc);
bool ff_vx265_location_present(uint64_t job, uint64_t enabled);
bool ff_vx265_chroma_location(uint64_t job, uint64_t location);
bool ff_vx265_parse_sar(uint64_t job, uint64_t n, uint64_t d, uint64_t limit, uint64_t *rc);
bool ff_vx265_sar(uint64_t job, uint64_t *n, uint64_t *d);
bool ff_vx265_rgb_matrix(uint64_t job);
bool ff_vx265_color_space(uint64_t job, uint64_t csp);
bool ff_vx265_metadata(uint64_t job, uint64_t *cll, uint64_t *mdcv);
bool ff_vx265_store_cll(uint64_t job);
bool ff_vx265_display_component(uint64_t job, uint64_t dest, uint64_t source, uint64_t scale);
bool ff_vx265_parse_display(uint64_t job, uint64_t *rc);
bool ff_vx265_numbers(uint64_t job, uint64_t key, uint64_t *bits);
bool ff_vx265_parse_int(uint64_t job, uint64_t key, uint64_t value, uint64_t *rc);
bool ff_vx265_parse_float(uint64_t job, uint64_t key, uint64_t bits, uint64_t capacity, uint64_t *rc);
bool ff_vx265_rate_values(uint64_t job, uint64_t *rate, uint64_t *buffer, uint64_t *max);
bool ff_vx265_abr(uint64_t job, uint64_t kbps);
bool ff_vx265_vbv(uint64_t job, uint64_t size, uint64_t max, uint64_t *stored_size, uint64_t *stored_max, uint64_t *stored_rate);
bool ff_vx265_allocate_cpb(uint64_t job, uint64_t *found);
bool ff_vx265_set_cpb(uint64_t job, uint64_t size, uint64_t max, uint64_t average);
bool ff_vx265_repeat_headers(uint64_t job);
bool ff_vx265_next_option(uint64_t job, uint64_t *found);
bool ff_vx265_option_key_byte(uint64_t job, uint64_t offset, uint64_t *byte);
bool ff_vx265_parse_option(uint64_t job, uint64_t *rc);
bool ff_vx265_controls(uint64_t job, uint64_t *stats, uint64_t *profile);
bool ff_vx265_parse_stats(uint64_t job, uint64_t *rc);
bool ff_vx265_occupancy(uint64_t job, uint64_t *size, uint64_t *initial, uint64_t *fraction);
bool ff_vx265_set_occupancy(uint64_t job, uint64_t bits);
bool ff_vx265_profile_apply(uint64_t job, uint64_t *rc);
bool ff_vx265_capabilities(uint64_t job, uint64_t *dovi, uint64_t *alpha);
bool ff_vx265_configure_dovi(uint64_t job, uint64_t *rc, uint64_t *profile, uint64_t *compatibility);
bool ff_vx265_set_dovi(uint64_t job, uint64_t profile);
bool ff_vx265_parse_alpha(uint64_t job, uint64_t *rc);
bool ff_vx265_open_encoder(uint64_t job, uint64_t *opened);
bool ff_vx265_encoder_headers(uint64_t job, uint64_t *size, uint64_t *padding);
bool ff_vx265_allocate_extra(uint64_t job, uint64_t size, uint64_t *found);
bool ff_vx265_install_extra(uint64_t job, uint64_t size, uint64_t total);
bool ff_vx265_close_encoder(uint64_t job);
bool ff_vx265_choices(uint64_t job, uint64_t group, uint64_t index, uint64_t *entry);
bool ff_vx265_log_choice(uint64_t job, uint64_t entry);
bool ff_vx265_config_note(uint64_t job, uint64_t event, uint64_t arg);
#endif
