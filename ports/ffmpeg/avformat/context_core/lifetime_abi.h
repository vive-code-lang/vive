/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FORMAT_LIFETIME_ABI_H
#define VIVE_FORMAT_LIFETIME_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_format_lifetime_free_stream(uint64_t slot);
bool vive_format_lifetime_free_group(uint64_t slot);
bool vive_format_lifetime_remove_stream(uint64_t ctx, uint64_t stream);
bool vive_format_lifetime_remove_group(uint64_t ctx, uint64_t group);
bool vive_format_lifetime_flush(uint64_t ctx);
bool vive_format_lifetime_free_context(uint64_t ctx);
bool vive_format_lifetime_clone(uint64_t ctx, uint64_t src, uint64_t *stream);

bool ff_vive_life_load(uint64_t slot, uint64_t *value);
bool ff_vive_life_freep(uint64_t slot);
bool ff_vive_life_free(uint64_t object);
bool ff_vive_life_unref(uint64_t packet);
bool ff_vive_life_packet_free(uint64_t slot);
bool ff_vive_life_parser_close(uint64_t parser);
bool ff_vive_life_codec_free(uint64_t slot);
bool ff_vive_life_filter_free(uint64_t slot);
bool ff_vive_life_dict_free(uint64_t slot);
bool ff_vive_life_params_free(uint64_t slot);
bool ff_vive_life_list_free(uint64_t list);
bool ff_vive_life_options_free(uint64_t object);
bool ff_vive_life_picture(uint64_t stream, uint64_t *packet, uint64_t *data);
bool ff_vive_life_codec_storage(uint64_t stream, uint64_t *parser, uint64_t *codec, uint64_t *filter, uint64_t *index, uint64_t *probe, uint64_t *packet, uint64_t *extra, uint64_t *info);
bool ff_vive_life_stream_storage(uint64_t stream, uint64_t *metadata, uint64_t *params, uint64_t *priv);
bool ff_vive_life_error_storage(uint64_t stream, uint64_t *slot);
bool ff_vive_life_group_storage(uint64_t group, uint64_t *streams, uint64_t *metadata, uint64_t *priv);
bool ff_vive_life_group_params(uint64_t group, uint64_t *kind, uint64_t *slot);
bool ff_vive_life_element_free(uint64_t slot);
bool ff_vive_life_mix_free(uint64_t slot);
bool ff_vive_life_offset_storage(uint64_t grid, uint64_t *slot);
bool ff_vive_life_tile_side_data(uint64_t grid);
bool ff_vive_life_stream_count(uint64_t ctx, uint64_t *count);
bool ff_vive_life_set_stream_count(uint64_t ctx, uint64_t count);
bool ff_vive_life_stream_slot(uint64_t ctx, uint64_t index, uint64_t *slot);
bool ff_vive_life_group_count(uint64_t ctx, uint64_t *count);
bool ff_vive_life_set_group_count(uint64_t ctx, uint64_t count);
bool ff_vive_life_group_slot(uint64_t ctx, uint64_t index, uint64_t *slot);
bool ff_vive_life_program_count(uint64_t ctx, uint64_t *count);
bool ff_vive_life_set_program_count(uint64_t ctx, uint64_t count);
bool ff_vive_life_program_slot(uint64_t ctx, uint64_t index, uint64_t *slot);
bool ff_vive_life_chapter_count(uint64_t ctx, uint64_t *count);
bool ff_vive_life_set_chapter_count(uint64_t ctx, uint64_t count);
bool ff_vive_life_chapter_slot(uint64_t ctx, uint64_t index, uint64_t *slot);
bool ff_vive_life_lists(uint64_t ctx, uint64_t *parsed, uint64_t *buffered, uint64_t *raw);
bool ff_vive_life_raw_size(uint64_t ctx, uint64_t size);
bool ff_vive_life_mux_state(uint64_t ctx, uint64_t *deinit, uint64_t *initialized);
bool ff_vive_life_deinit(uint64_t ctx);
bool ff_vive_life_private_options(uint64_t ctx, uint64_t output, uint64_t *klass, uint64_t *data);
bool ff_vive_life_program_storage(uint64_t program, uint64_t *metadata, uint64_t *indices);
bool ff_vive_life_chapter_metadata(uint64_t chapter, uint64_t *metadata);
bool ff_vive_life_context_storage(uint64_t ctx, uint64_t *streams, uint64_t *groups, uint64_t *programs, uint64_t *priv, uint64_t *chapters, uint64_t *url, uint64_t *name);
bool ff_vive_life_internal_storage(uint64_t ctx, uint64_t *metadata, uint64_t *id3, uint64_t *packet, uint64_t *parse);
bool ff_vive_life_has_input(uint64_t ctx, uint64_t *yes);
bool ff_vive_life_new_stream(uint64_t ctx, uint64_t *stream);
bool ff_vive_life_copy_header(uint64_t dst, uint64_t src);
bool ff_vive_life_copy_dict(uint64_t dst, uint64_t source, uint64_t *status);
bool ff_vive_life_copy_params(uint64_t dst, uint64_t source, uint64_t *status);
bool ff_vive_life_ref_packet(uint64_t dst, uint64_t src, uint64_t *status);
#endif
