/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_LCEVC_SYNTAX_H
#define VIVE_LCEVC_SYNTAX_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_lcss_begin_block(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_lcss_block_size(uint64_t, uint64_t *);
bool ff_lcss_bounded(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_lcss_count(uint64_t, uint64_t *);
bool ff_lcss_current_block(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_lcss_custom_size(uint64_t, uint64_t, uint64_t *);
bool ff_lcss_dispatch(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_lcss_encoded_input(uint64_t, uint64_t, uint64_t);
bool ff_lcss_encoded_output(uint64_t);
bool ff_lcss_filler_bytes(uint64_t, uint64_t *);
bool ff_lcss_finish_block(uint64_t, uint64_t);
bool ff_lcss_global_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_lcss_header(uint64_t, uint64_t);
bool ff_lcss_indexed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_lcss_infer_error(uint64_t, uint64_t, uint64_t);
bool ff_lcss_invalid(uint64_t, uint64_t, uint64_t);
bool ff_lcss_load(uint64_t, uint64_t, uint64_t *);
bool ff_lcss_lookup(uint64_t, uint64_t, uint64_t *);
bool ff_lcss_mb(uint64_t, uint64_t, uint64_t *);
bool ff_lcss_more(uint64_t, uint64_t *);
bool ff_lcss_new_payload(uint64_t);
bool ff_lcss_peek_byte(uint64_t, uint64_t *);
bool ff_lcss_picture_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_lcss_plain(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_lcss_position(uint64_t, uint64_t *);
bool ff_lcss_prev_dither(uint64_t, uint64_t *);
bool ff_lcss_raw_area(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_lcss_raw_element(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_lcss_remaining_bytes(uint64_t, uint64_t *);
bool ff_lcss_remember(uint64_t, uint64_t);
bool ff_lcss_reset_writer(uint64_t);
bool ff_lcss_restore_trace(uint64_t);
bool ff_lcss_save_dither(uint64_t, uint64_t);
bool ff_lcss_save_writer(uint64_t, uint64_t);
bool ff_lcss_sei(uint64_t, uint64_t, uint64_t);
bool ff_lcss_set_extension(uint64_t, uint64_t);
bool ff_lcss_set_filler(uint64_t, uint64_t);
bool ff_lcss_set_size(uint64_t, uint64_t);
bool ff_lcss_store(uint64_t, uint64_t, uint64_t);
bool ff_lcss_tail(uint64_t, uint64_t, uint64_t *);
bool ff_lcss_token(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_lcss_ue(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_lcss_additional(uint64_t, uint64_t);
bool vive_lcss_encoded(uint64_t, uint64_t);
bool vive_lcss_filler(uint64_t, uint64_t);
bool vive_lcss_global(uint64_t, uint64_t);
bool vive_lcss_nal(uint64_t, uint64_t, uint64_t);
bool vive_lcss_picture(uint64_t, uint64_t, uint64_t);
bool vive_lcss_read_mb(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_lcss_sequence(uint64_t, uint64_t);
bool vive_lcss_write_mb(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
