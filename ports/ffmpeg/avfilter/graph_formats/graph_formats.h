/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_GRAPH_FORMATS_H
#define VIVE_FFMPEG_GRAPH_FORMATS_H
#include <stdbool.h>
#include <stdint.h>

bool vgf_link_config(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vgf_vacant(uint64_t, uint64_t, uint64_t *);
bool vgf_link_type(uint64_t, uint64_t *);
bool vgf_attach(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vgf_references(uint64_t, uint64_t, uint64_t *);
bool vgf_release(uint64_t, uint64_t);
bool vgf_pixel_list(uint64_t, uint64_t *);
bool vgf_sample_list(uint64_t, uint64_t *);
bool vgf_single_pixel(uint64_t, uint64_t *);
bool vgf_single_sample(uint64_t, uint64_t *);
bool vgf_first_type(uint64_t, uint64_t, uint64_t *);
bool vgf_all_formats(uint64_t, uint64_t *);
bool vgf_common(uint64_t, uint64_t, uint64_t *);
bool vgf_spaces(uint64_t, uint64_t *);
bool vgf_ranges(uint64_t, uint64_t *);
bool vgf_alpha(uint64_t, uint64_t *);
bool vgf_channels(uint64_t, uint64_t *);
bool vgf_rates(uint64_t, uint64_t *);

bool vive_graph_formats_connect(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t *);
bool vive_graph_formats_default(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
