/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_READ_ABI_H
#define VIVE_DEMUX_READ_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_demux_read_close_codec(uint64_t stream, uint64_t *status);
bool vive_demux_read_internal(uint64_t ctx, uint64_t packet, uint64_t *status);
bool vive_demux_read_frame(uint64_t ctx, uint64_t packet, uint64_t *status);

bool ff_vive_rd_errors(uint64_t *nomem, uint64_t *again, uint64_t *eof, uint64_t *nooption);
bool ff_vive_rd_codec_state(uint64_t stream, uint64_t *old, uint64_t *codec, uint64_t *current, uint64_t *wanted);
bool ff_vive_rd_decoder(uint64_t id, uint64_t *codec);
bool ff_vive_rd_alloc_codec(uint64_t codec, uint64_t *fresh);
bool ff_vive_rd_alloc_par(uint64_t *par);
bool ff_vive_rd_from_codec(uint64_t par, uint64_t old, uint64_t *status);
bool ff_vive_rd_to_codec(uint64_t fresh, uint64_t par, uint64_t *status);
bool ff_vive_rd_copy_timebase(uint64_t fresh, uint64_t old);
bool ff_vive_rd_replace_codec(uint64_t stream, uint64_t fresh);
bool ff_vive_rd_free_codec(uint64_t fresh);
bool ff_vive_rd_free_par(uint64_t par);
bool ff_vive_rd_flags(uint64_t ctx, uint64_t *flags, uint64_t *debug, uint64_t *format);
bool ff_vive_rd_parse_head(uint64_t ctx, uint64_t *head);
bool ff_vive_rd_read(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_rd_parse_state(uint64_t stream, uint64_t *parser, uint64_t *need, uint64_t *discard, uint64_t *index);
bool ff_vive_rd_parse(uint64_t ctx, uint64_t packet, uint64_t index, uint64_t flush, uint64_t *status);
bool ff_vive_rd_packet_fields(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *flags);
bool ff_vive_rd_duration(uint64_t packet, uint64_t *ticks);
bool ff_vive_rd_mark_packet(uint64_t stream);
bool ff_vive_rd_new_extra(uint64_t packet, uint64_t *present);
bool ff_vive_rd_mark_update(uint64_t stream);
bool ff_vive_rd_codec_extra(uint64_t stream, uint64_t *present);
bool ff_vive_rd_reset_extract(uint64_t stream);
bool ff_vive_rd_extract(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t *status);
bool ff_vive_rd_unref(uint64_t packet);
bool ff_vive_rd_log_invalid(uint64_t ctx, uint64_t packet);
bool ff_vive_rd_log_frame(uint64_t ctx, uint64_t packet, uint64_t done);
bool ff_vive_rd_new_parser(uint64_t stream, uint64_t *parser);
bool ff_vive_rd_no_parser(uint64_t ctx, uint64_t stream);
bool ff_vive_rd_disable_parser(uint64_t stream);
bool ff_vive_rd_parser_flag(uint64_t parser, uint64_t flag);
bool ff_vive_rd_compute_fields(uint64_t ctx, uint64_t stream, uint64_t packet, uint64_t missing);
bool ff_vive_rd_reduce(uint64_t ctx, uint64_t stream);
bool ff_vive_rd_index_key(uint64_t stream, uint64_t packet);
bool ff_vive_rd_copy_rates(uint64_t stream);
bool ff_vive_rd_copy_layout(uint64_t stream, uint64_t *status);
bool ff_vive_rd_copy_id(uint64_t stream);
bool ff_vive_rd_found_key(uint64_t stream);
bool ff_vive_rd_await_key(uint64_t stream, uint64_t *skip);
bool ff_vive_rd_dequeue_parsed(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_rd_padding(uint64_t stream, uint64_t *first, uint64_t *last, uint64_t *start, uint64_t *skip);
bool ff_vive_rd_samples(uint64_t stream, uint64_t ticks, uint64_t *count);
bool ff_vive_rd_set_skip(uint64_t stream, uint64_t count);
bool ff_vive_rd_skip_side(uint64_t packet, uint64_t *data);
bool ff_vive_rd_little32(uint64_t data, uint64_t offset, uint64_t value);
bool ff_vive_rd_log_skip(uint64_t ctx, uint64_t skip, uint64_t discard);
bool ff_vive_rd_metafree(uint64_t ctx, uint64_t *value);
bool ff_vive_rd_query_tags(uint64_t ctx, uint64_t *status, uint64_t *tags);
bool ff_vive_rd_updated_tags(uint64_t ctx);
bool ff_vive_rd_copy_tags(uint64_t ctx, uint64_t tags);
bool ff_vive_rd_free_tags(uint64_t tags);
bool ff_vive_rd_clear_tags(uint64_t ctx);
bool ff_vive_rd_set_metafree(uint64_t ctx, uint64_t value);
bool ff_vive_rd_io_status(uint64_t ctx, uint64_t *error);
bool ff_vive_rd_buffered(uint64_t ctx, uint64_t *head);
bool ff_vive_rd_entry(uint64_t node, uint64_t *packet, uint64_t *next);
bool ff_vive_rd_drain(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_rd_buffer(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_rd_timestamp_bits(uint64_t stream, uint64_t *bits);
bool ff_vive_rd_set_pts(uint64_t packet, uint64_t value);
bool ff_vive_rd_set_times(uint64_t packet, uint64_t pts, uint64_t dts);
#endif
