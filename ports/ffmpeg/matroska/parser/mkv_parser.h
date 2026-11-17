/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MKV_PARSER_H
#define VIVE_MKV_PARSER_H
#include <stdbool.h>
#include <stdint.h>

bool vive_mkv_parse_maximum(uint64_t, uint64_t *);
bool vive_mkv_parse_element(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_mkv_p_context(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_io(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_top(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_id(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_set_id(uint64_t, uint64_t);
bool ff_vive_mkv_p_pop(uint64_t);
bool ff_vive_mkv_p_log(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mkv_p_lookup(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_location(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_list_count(uint64_t, uint64_t *);
bool ff_vive_mkv_p_append(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_length(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_recovery(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_unknowns(uint64_t, uint64_t);
bool ff_vive_mkv_p_good_pos(uint64_t, uint64_t);
bool ff_vive_mkv_p_limit(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_skip(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_skip_last(uint64_t);
bool ff_vive_mkv_p_uint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_sint(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_float(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_text(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_binary(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_cue(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_segment(uint64_t, uint64_t);
bool ff_vive_mkv_p_cues(uint64_t);
bool ff_vive_mkv_p_occurrence(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_mark(uint64_t, uint64_t);
bool ff_vive_mkv_p_nested(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mkv_p_counted(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mkv_p_save_count(uint64_t, uint64_t);
#endif
