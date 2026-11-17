/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVFORMAT_SELECT_ABI_H
#define VIVE_AVFORMAT_SELECT_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_format_select_group_name(uint64_t kind, uint64_t count, uint64_t *index);
bool vive_format_select_program(uint64_t ctx, uint64_t id, uint64_t *program);
bool vive_format_select_add(uint64_t ctx, uint64_t id, uint64_t index);
bool vive_format_select_next_program(uint64_t ctx, uint64_t last, uint64_t stream_index, uint64_t *program);
bool vive_format_select_default_stream(uint64_t ctx, uint64_t *index);
bool vive_format_select_best(uint64_t ctx, uint64_t media, uint64_t wanted, uint64_t related,
                             uint64_t decode, uint64_t *index, uint64_t *decoder);
bool vive_format_select_decoder(uint64_t ctx, uint64_t stream, uint64_t id, uint64_t *decoder);

bool ff_vive_fsel_counts(uint64_t ctx, uint64_t *streams, uint64_t *programs);
bool ff_vive_fsel_stream(uint64_t ctx, uint64_t index, uint64_t *handle);
bool ff_vive_fsel_program(uint64_t ctx, uint64_t index, uint64_t *handle);
bool ff_vive_fsel_details(uint64_t program, uint64_t *id, uint64_t *members);
bool ff_vive_fsel_member(uint64_t program, uint64_t index, uint64_t *stream_index);
bool ff_vive_fsel_new_program(uint64_t ctx, uint64_t id);
bool ff_vive_fsel_allocate(uint64_t *program);
bool ff_vive_fsel_publish(uint64_t ctx, uint64_t program, uint64_t *status);
bool ff_vive_fsel_free(uint64_t program);
bool ff_vive_fsel_init(uint64_t program, uint64_t id, uint64_t discard, uint64_t version, uint64_t missing, uint64_t wrap);
bool ff_vive_fsel_invalid_index(uint64_t ctx, uint64_t index);
bool ff_vive_fsel_grow(uint64_t program, uint64_t count, uint64_t *entries);
bool ff_vive_fsel_append(uint64_t program, uint64_t entries, uint64_t count, uint64_t stream_index);
bool ff_vive_fsel_selection(uint64_t stream, uint64_t *media, uint64_t *codec, uint64_t *disposition, uint64_t *frames, uint64_t *discard);
bool ff_vive_fsel_format(uint64_t stream, uint64_t *width, uint64_t *height, uint64_t *rate, uint64_t *channels, uint64_t *bitrate);
bool ff_vive_fsel_overrides(uint64_t ctx, uint64_t *video, uint64_t *audio, uint64_t *subtitle);
bool ff_vive_fsel_lookup(uint64_t codec, uint64_t *handle);
bool ff_vive_fsel_errors(uint64_t *no_stream, uint64_t *no_decoder);
#endif
