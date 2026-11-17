/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CODEC_METADATA_H
#define VIVE_CODEC_METADATA_H
#include <stdbool.h>
#include <stdint.h>

bool vive_vp9_metadata(uint64_t bsf, uint64_t fragment, uint64_t count,
                       uint64_t space, uint64_t range, uint64_t previous, uint64_t *warnings);
bool vive_mpeg2_metadata_invalid(uint64_t primaries, uint64_t transfer,
                                uint64_t matrix, uint64_t *option);
bool vive_mpeg2_metadata(uint64_t job, uint64_t bsf, uint64_t fragment, uint64_t count,
                        uint64_t have_aspect, uint64_t have_rate, uint64_t video,
                        uint64_t primaries, uint64_t transfer, uint64_t matrix,
                        uint64_t previous, uint64_t *warned);
bool vive_av1_metadata(uint64_t job, uint64_t bsf, uint64_t fragment, uint64_t count,
                      uint64_t packet, uint64_t delimiter, uint64_t padding,
                      uint64_t primaries, uint64_t transfer, uint64_t matrix,
                      uint64_t range, uint64_t chroma, uint64_t ticks, uint64_t num_ticks);
bool vive_apv_metadata(uint64_t fragment, uint64_t count, uint64_t primaries,
                      uint64_t transfer, uint64_t matrix, uint64_t range);

bool ff_vive_vp9_md_frame(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vp9_md_warning(uint64_t, uint64_t);
bool ff_vive_vp9_md_color(uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_m2_md_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_m2_md_extension(uint64_t, uint64_t *);
bool ff_vive_m2_md_warning(uint64_t);
bool ff_vive_m2_md_reduce_aspect(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_m2_md_aspect(uint64_t, uint64_t);
bool ff_vive_m2_md_closest_rate(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_m2_md_rate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_m2_md_dimensions(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_m2_md_insert(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_m2_md_read_display(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_m2_md_write_display(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

bool ff_vive_av1_md_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_av1_md_read(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_av1_md_color(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_av1_md_warning(uint64_t, uint64_t);
bool ff_vive_av1_md_range(uint64_t, uint64_t);
bool ff_vive_av1_md_chroma(uint64_t, uint64_t);
bool ff_vive_av1_md_reduce_ticks(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_av1_md_time(uint64_t, uint64_t, uint64_t);
bool ff_vive_av1_md_interval(uint64_t, uint64_t);
bool ff_vive_av1_md_delete(uint64_t, uint64_t);
bool ff_vive_av1_md_insert(uint64_t);

bool ff_vive_apv_md_unit(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_apv_md_read(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_apv_md_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
