/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFPROBE_STREAMS_API_H
#define VIVE_FFPROBE_STREAMS_API_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_ffprobe_stream_record(uint64_t out, uint64_t io, uint64_t decoder, uint64_t bitexact,
                                uint64_t analyze, uint64_t read_frames, uint64_t private_data,
                                uint64_t dump, uint64_t dispositions, uint64_t tags, uint64_t *status);
bool vive_ffprobe_stream_list(uint64_t out, uint64_t file, uint64_t count, uint64_t section, uint64_t *status);
bool vive_ffprobe_stream_dispositions(uint64_t out, uint64_t mask, uint64_t section);

bool ff_vive_stream_analysis(uint64_t io, uint64_t *captions, uint64_t *grain);
bool ff_vive_stream_aspect(uint64_t io, uint64_t *num, uint64_t *den);
bool ff_vive_stream_audio_fields(uint64_t io, uint64_t *format, uint64_t *rate, uint64_t *channels,
                                 uint64_t *specified, uint64_t *depth, uint64_t *padding);
bool ff_vive_stream_begin(uint64_t out, uint64_t section);
bool ff_vive_stream_chars(uint64_t a, uint64_t b, uint64_t index, uint64_t *left, uint64_t *right);
bool ff_vive_stream_coded(uint64_t io, uint64_t *width, uint64_t *height, uint64_t *refs);
bool ff_vive_stream_colors(uint64_t io, uint64_t *range, uint64_t *space, uint64_t *trc,
                           uint64_t *primaries, uint64_t *chroma);
bool ff_vive_stream_counts(uint64_t io, uint64_t *frames, uint64_t *read_frames, uint64_t *read_packets);
bool ff_vive_stream_data(uint64_t io);
bool ff_vive_stream_data_hash(uint64_t io);
bool ff_vive_stream_decoder_rate(uint64_t io, uint64_t *rate, uint64_t *bits);
bool ff_vive_stream_disposition_name(uint64_t mask, uint64_t *name);
bool ff_vive_stream_end(uint64_t out);
bool ff_vive_stream_extra_size(uint64_t io, uint64_t *size);
bool ff_vive_stream_fields(uint64_t io, uint64_t *index, uint64_t *descriptor, uint64_t *name,
                           uint64_t *long_name, uint64_t *profile, uint64_t *known, uint64_t *media,
                           uint64_t *media_name, uint64_t *tag, uint64_t *tag_name);
bool ff_vive_stream_free_option(uint64_t value);
bool ff_vive_stream_geometry(uint64_t io, uint64_t *width, uint64_t *height, uint64_t *delay,
                             uint64_t *level, uint64_t *order);
bool ff_vive_stream_hex(uint64_t io, uint64_t value, uint64_t digits, uint64_t *name);
bool ff_vive_stream_identity(uint64_t io, uint64_t *show_id, uint64_t *id);
bool ff_vive_stream_layout(uint64_t io, uint64_t *name);
bool ff_vive_stream_metadata(uint64_t io, uint64_t *mask, uint64_t *dict, uint64_t *sides);
bool ff_vive_stream_mime(uint64_t io, uint64_t *status, uint64_t *name);
bool ff_vive_stream_named_int(uint64_t out, uint64_t key, uint64_t value);
bool ff_vive_stream_named_text(uint64_t out, uint64_t key, uint64_t value, uint64_t validate, uint64_t *status);
bool ff_vive_stream_option(uint64_t object, uint64_t previous, uint64_t *next, uint64_t *exported, uint64_t *key);
bool ff_vive_stream_option_value(uint64_t object, uint64_t key, uint64_t *status, uint64_t *value);
bool ff_vive_stream_pixel(uint64_t io, uint64_t *name);
bool ff_vive_stream_prefix(uint64_t io, uint64_t name, uint64_t length, uint64_t *value);
bool ff_vive_stream_privates(uint64_t io, uint64_t *decoder, uint64_t *format);
bool ff_vive_stream_profile(uint64_t io, uint64_t *name);
bool ff_vive_stream_rates(uint64_t io, uint64_t *rn, uint64_t *rd, uint64_t *an, uint64_t *ad,
                          uint64_t *tn, uint64_t *td);
bool ff_vive_stream_reduce(uint64_t n, uint64_t d, uint64_t limit, uint64_t *num, uint64_t *den);
bool ff_vive_stream_row(uint64_t out, uint64_t file, uint64_t index, uint64_t *status);
bool ff_vive_stream_sections(uint64_t io, uint64_t *header, uint64_t *disp, uint64_t *tags, uint64_t *sides);
bool ff_vive_stream_selected(uint64_t index, uint64_t *yes);
bool ff_vive_stream_side_data(uint64_t io, uint64_t index);
bool ff_vive_stream_swapped_pixel(uint64_t io, uint64_t *name);
bool ff_vive_stream_tag(uint64_t dict, uint64_t previous, uint64_t *next, uint64_t *key, uint64_t *value);
bool ff_vive_stream_timing(uint64_t io, uint64_t *start, uint64_t *duration, uint64_t *rate);
bool ff_vive_stream_units(uint64_t *hertz, uint64_t *bps);
bool ff_vive_stream_unsigned_text(uint64_t out, const uint8_t *key, size_t key_size, uint64_t value);
#endif
