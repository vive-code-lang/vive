/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_DESCRIPTION_H
#define VIVE_CODEC_DESCRIPTION_H
#include <stdbool.h>
#include <stdint.h>

bool vive_cd_describe(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t *result);
bool ff_vive_cd_audio(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cd_begin(uint64_t);
bool ff_vive_cd_char(uint64_t, uint64_t);
bool ff_vive_cd_chroma(uint64_t, uint64_t *);
bool ff_vive_cd_clock(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cd_component_depth(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cd_dimensions(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cd_flags(uint64_t, uint64_t *);
bool ff_vive_cd_fourcc(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cd_gcd(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cd_head(uint64_t, uint64_t *);
bool ff_vive_cd_layout(uint64_t);
bool ff_vive_cd_level(uint64_t *);
bool ff_vive_cd_media(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cd_pixel_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cd_pixel_name(uint64_t, uint64_t *);
bool ff_vive_cd_position(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cd_primaries(uint64_t, uint64_t *);
bool ff_vive_cd_put_aspect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_bpc(uint64_t, uint64_t);
bool ff_vive_cd_put_captions(uint64_t);
bool ff_vive_cd_put_coded(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_colors(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_delay(uint64_t, uint64_t);
bool ff_vive_cd_put_grain(uint64_t);
bool ff_vive_cd_put_heading(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_list(uint64_t, uint64_t);
bool ff_vive_cd_put_lossless(uint64_t);
bool ff_vive_cd_put_max_rate(uint64_t, uint64_t);
bool ff_vive_cd_put_padding(uint64_t, uint64_t);
bool ff_vive_cd_put_paren(uint64_t, uint64_t);
bool ff_vive_cd_put_pass_one(uint64_t);
bool ff_vive_cd_put_pass_two(uint64_t);
bool ff_vive_cd_put_pixel(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_precision(uint64_t, uint64_t);
bool ff_vive_cd_put_quality(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_rate(uint64_t, uint64_t);
bool ff_vive_cd_put_reference_many(uint64_t, uint64_t);
bool ff_vive_cd_put_reference_one(uint64_t, uint64_t);
bool ff_vive_cd_put_sample(uint64_t, uint64_t);
bool ff_vive_cd_put_sample_rate(uint64_t, uint64_t);
bool ff_vive_cd_put_size(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_subtitle(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_tag(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_put_text(uint64_t, uint64_t);
bool ff_vive_cd_put_time(uint64_t, uint64_t, uint64_t);
bool ff_vive_cd_range(uint64_t, uint64_t *);
bool ff_vive_cd_rates(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cd_reduce(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_cd_same(uint64_t, uint64_t, uint64_t *);
bool ff_vive_cd_sample_name(uint64_t, uint64_t *);
bool ff_vive_cd_sample_width(uint64_t, uint64_t *);
bool ff_vive_cd_separator(uint64_t, uint64_t *);
bool ff_vive_cd_set_head(uint64_t, uint64_t);
bool ff_vive_cd_set_length(uint64_t, uint64_t);
bool ff_vive_cd_space(uint64_t, uint64_t *);
bool ff_vive_cd_transfer(uint64_t, uint64_t *);
bool ff_vive_cd_video_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_cd_word_bottom(uint64_t *);
bool ff_vive_cd_word_bottom_swapped(uint64_t *);
bool ff_vive_cd_word_none(uint64_t *);
bool ff_vive_cd_word_progressive(uint64_t *);
bool ff_vive_cd_word_separator(uint64_t *);
bool ff_vive_cd_word_top(uint64_t *);
bool ff_vive_cd_word_top_swapped(uint64_t *);
bool ff_vive_cd_word_unknown(uint64_t *);
#endif
