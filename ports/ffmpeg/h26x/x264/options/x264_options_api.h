/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_X264_OPTIONS_H
#define VIVE_X264_OPTIONS_H
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>

bool vive_x264_pixel_format(const uint8_t *formats, size_t formats_len, const uint8_t *codes, size_t codes_len,
                            uint64_t format, uint64_t big_endian, uint64_t *csp, uint64_t *legacy_full);
bool vive_x264_parse_option(uint64_t job, uint64_t key, uint64_t value, uint64_t bad_name, uint64_t bad_allocation,
                            uint64_t has_allocation_error, uint64_t invalid, uint64_t no_memory, uint64_t *status);
bool vive_x264_option_string(const uint8_t *text, size_t length, uint64_t job, uint64_t *status);
bool vive_x264_configure(uint64_t job, uint64_t invalid, uint64_t no_memory, uint64_t external,
                         uint64_t build, uint64_t allocation_failure, uint64_t *status);
bool vive_x264_mastering_display(uint64_t job, uint64_t has_primaries, uint64_t has_luminance);
bool vive_x264_initial_side_data(uint64_t job, uint64_t has_light_level, uint64_t has_mastering);

#define XCO_INTEGER(name, source, target) \
    bool ff_vive_xo_get_##name(uint64_t job, uint64_t *value); \
    bool ff_vive_xo_put_##name(uint64_t job, uint64_t value);
#define XCO_FLOAT XCO_INTEGER
#include "fields.inc"
#undef XCO_FLOAT
#undef XCO_INTEGER

bool ff_vive_xo_apply_direct(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_apply_preset(uint64_t, uint64_t *);
bool ff_vive_xo_apply_profile(uint64_t, uint64_t *);
bool ff_vive_xo_bitrate(uint64_t, uint64_t);
bool ff_vive_xo_catalog_end(uint64_t);
bool ff_vive_xo_catalog_entry(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_catalog_header(uint64_t, uint64_t);
bool ff_vive_xo_constant_rate(uint64_t);
bool ff_vive_xo_cpb(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_custom_text(uint64_t, uint64_t *);
bool ff_vive_xo_deblocking(uint64_t, uint64_t);
bool ff_vive_xo_defaults(uint64_t);
bool ff_vive_xo_delay(uint64_t, uint64_t *);
bool ff_vive_xo_diagnostic(uint64_t, uint64_t);
bool ff_vive_xo_dict_apply(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_dict_next(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_dict_warning(uint64_t, uint64_t);
bool ff_vive_xo_direct_error(uint64_t, uint64_t);
bool ff_vive_xo_direct_present(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_enable_mastering(uint64_t);
bool ff_vive_xo_extradata(uint64_t, uint64_t *);
bool ff_vive_xo_fast_pass(uint64_t);
bool ff_vive_xo_final_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_fullrange(uint64_t, uint64_t);
bool ff_vive_xo_hdr(uint64_t);
bool ff_vive_xo_headers(uint64_t, uint64_t);
bool ff_vive_xo_initial(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_initial_fill(uint64_t, uint64_t);
bool ff_vive_xo_install_format(uint64_t, uint64_t *);
bool ff_vive_xo_level_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_xo_level_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_light(uint64_t);
bool ff_vive_xo_location(uint64_t, uint64_t);
bool ff_vive_xo_log_name(uint64_t, uint64_t);
bool ff_vive_xo_mastering(uint64_t);
bool ff_vive_xo_mastering_luminance(uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_mastering_value(uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_matrix(uint64_t, uint64_t);
bool ff_vive_xo_max_b_zero(uint64_t);
bool ff_vive_xo_mb_info(uint64_t);
bool ff_vive_xo_mode_flags(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_mpeg_defaults(uint64_t);
bool ff_vive_xo_opaque(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_open(uint64_t, uint64_t *);
bool ff_vive_xo_parse(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_parse_diagnostic(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_parse_piece(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_pass_two(uint64_t);
bool ff_vive_xo_primary(uint64_t, uint64_t);
bool ff_vive_xo_profile_name(uint64_t, uint64_t, uint64_t *);
bool ff_vive_xo_qscale_warning(uint64_t);
bool ff_vive_xo_rate_mode(uint64_t, uint64_t);
bool ff_vive_xo_rates(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_xo_recon(uint64_t);
bool ff_vive_xo_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_reset_opaque(uint64_t);
bool ff_vive_xo_set_cpb(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_set_video(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_slice_threads(uint64_t, uint64_t);
bool ff_vive_xo_sony(uint64_t);
bool ff_vive_xo_string(uint64_t, uint64_t *);
bool ff_vive_xo_transfer(uint64_t, uint64_t);
bool ff_vive_xo_vbv(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_xo_video(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
