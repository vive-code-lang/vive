/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLAC_FORMAT_MUX_ABI_H
#define VIVE_FLAC_FORMAT_MUX_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_flac_format_mux_close(uint64_t);
bool vive_flac_format_mux_header(uint64_t, uint64_t *);
bool vive_flac_format_mux_init(uint64_t, uint64_t *);
bool vive_flac_format_mux_packet(uint64_t, uint64_t, uint64_t *);
bool vive_flac_format_mux_trailer(uint64_t, uint64_t *);
bool vive_flac_format_native_layout(uint64_t, uint64_t *);
bool vive_flac_format_prefix(uint8_t *, size_t, uint64_t, uint64_t);

bool ff_vive_flacf_audio(uint64_t, uint64_t);
bool ff_vive_flacf_clear_queue(uint64_t);
bool ff_vive_flacf_clone_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flacf_comments_length(uint64_t, uint64_t *);
bool ff_vive_flacf_comments_write(uint64_t);
bool ff_vive_flacf_diag(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_flacf_enqueue(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flacf_free_picture(uint64_t, uint64_t);
bool ff_vive_flacf_layout(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flacf_options(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flacf_packet_parts(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_flacf_patch_state(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_flacf_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flacf_picture_status(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flacf_pop(uint64_t, uint64_t *);
bool ff_vive_flacf_prefix(uint64_t, uint64_t *);
bool ff_vive_flacf_saved_picture(uint64_t, uint64_t, uint64_t *);
bool ff_vive_flacf_seek(uint64_t, uint64_t);
bool ff_vive_flacf_set_mask(uint64_t, uint64_t);
bool ff_vive_flacf_state(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flacf_store_extra(uint64_t, uint64_t);
bool ff_vive_flacf_stream(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_flacf_tell(uint64_t, uint64_t *);
bool ff_vive_flacf_unref(uint64_t);
bool ff_vive_flacf_waiting(uint64_t, uint64_t);
bool ff_vive_flacf_wb32(uint64_t, uint64_t);
bool ff_vive_flacf_write_audio(uint64_t, uint64_t);
bool ff_vive_flacf_write_info(uint64_t);
bool ff_vive_flacf_zeros(uint64_t, uint64_t);
#endif
