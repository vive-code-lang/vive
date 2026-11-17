/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_READ_PARSER_ABI_H
#define VIVE_DEMUX_READ_PARSER_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_demux_read_parser_packet(uint64_t ctx, uint64_t packet, uint64_t stream, uint64_t flush,
                                   uint64_t *status);

bool ff_vive_rp_nomem(uint64_t *status);
bool ff_vive_rp_state(uint64_t stream, uint64_t *parser, uint64_t *out, uint64_t *extra, uint64_t *length);
bool ff_vive_rp_source(uint64_t packet, uint64_t *data, uint64_t *size);
bool ff_vive_rp_times(uint64_t packet, uint64_t *pts, uint64_t *dts);
bool ff_vive_rp_parser_flags(uint64_t parser, uint64_t *flags);
bool ff_vive_rp_codec(uint64_t stream, uint64_t *id, uint64_t *kind);
bool ff_vive_rp_fields(uint64_t ctx, uint64_t stream, uint64_t parser, uint64_t packet, uint64_t dts, uint64_t pts);
bool ff_vive_rp_enqueue(uint64_t ctx, uint64_t packet, uint64_t *status);
bool ff_vive_rp_side_count(uint64_t packet, uint64_t *count);
bool ff_vive_rp_lookup_extra(uint64_t packet, uint64_t *sd);
bool ff_vive_rp_valid_extra(uint64_t size, uint64_t flush);
bool ff_vive_rp_extra_data(uint64_t sd, uint64_t *data, uint64_t *size);
bool ff_vive_rp_set_extra(uint64_t stream, uint64_t data, uint64_t size);
bool ff_vive_rp_split(uint64_t stream, uint64_t parser, uint64_t src, uint64_t out, uint64_t data, uint64_t size, uint64_t *count);
bool ff_vive_rp_clear_times(uint64_t packet);
bool ff_vive_rp_valid_consumed(uint64_t data, uint64_t used);
bool ff_vive_rp_side_list(uint64_t packet, uint64_t *list);
bool ff_vive_rp_attach_side(uint64_t out, uint64_t packet);
bool ff_vive_rp_side_at(uint64_t packet, uint64_t index, uint64_t *kind, uint64_t *size, uint64_t *source);
bool ff_vive_rp_add_side(uint64_t packet, uint64_t kind, uint64_t size, uint64_t *dest);
bool ff_vive_rp_copy(uint64_t dest, uint64_t source, uint64_t size);
bool ff_vive_rp_detach_side(uint64_t packet);
bool ff_vive_rp_ownership(uint64_t packet, uint64_t *buffer, uint64_t *data);
bool ff_vive_rp_reference(uint64_t out, uint64_t buffer, uint64_t *ref);
bool ff_vive_rp_retain(uint64_t out, uint64_t *status);
bool ff_vive_rp_timing(uint64_t parser, uint64_t stream, uint64_t packet, uint64_t *complete, uint64_t *source, uint64_t *samples, uint64_t *rate, uint64_t *num, uint64_t *den);
bool ff_vive_rp_parser_fields(uint64_t stream, uint64_t parser, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *pos, uint64_t *offset, uint64_t *need, uint64_t *key, uint64_t *picture);
bool ff_vive_rp_flags(uint64_t packet, uint64_t *flags);
bool ff_vive_rp_write_fields(uint64_t packet, uint64_t duration, uint64_t index, uint64_t pts, uint64_t dts, uint64_t pos, uint64_t flags);
bool ff_vive_rp_close(uint64_t stream, uint64_t parser);
bool ff_vive_rp_unref(uint64_t packet);
#endif
