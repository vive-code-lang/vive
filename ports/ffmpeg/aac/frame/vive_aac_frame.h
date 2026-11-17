/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AAC_FRAME_H
#define VIVE_AAC_FRAME_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_aac_frame_bytes(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_aac_frame_packet(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aac_frame_latm(uint64_t, uint64_t, uint64_t *);
bool vive_aac_frame_synthesize(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_frame_ics(uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_aac_frame_pair(uint64_t, uint64_t);
bool ff_aac_frame_read(uint64_t, uint64_t, uint64_t *);
bool ff_aac_frame_sync(uint64_t, uint64_t *);
bool ff_aac_frame_position(uint64_t, uint64_t *);
bool ff_aac_frame_left(uint64_t, uint64_t *);
bool ff_aac_frame_skip(uint64_t, uint64_t);
bool ff_aac_frame_align(uint64_t);
bool ff_aac_frame_codec(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_frame_channels(uint64_t, uint64_t *);
bool ff_aac_frame_begin(uint64_t, uint64_t);
bool ff_aac_frame_configure(uint64_t);
bool ff_aac_frame_profile(uint64_t, uint64_t);
bool ff_aac_frame_push(uint64_t, uint64_t *);
bool ff_aac_frame_restore(uint64_t);
bool ff_aac_frame_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_frame_channel(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_aac_frame_single(uint64_t, uint64_t);
bool ff_aac_frame_pair(uint64_t, uint64_t);
bool ff_aac_frame_coupling(uint64_t, uint64_t);
bool ff_aac_frame_extension(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_aac_frame_program(uint64_t, uint64_t, uint64_t *);
bool ff_aac_frame_apply_program(uint64_t, uint64_t);
bool ff_aac_frame_er_count(uint64_t, uint64_t *);
bool ff_aac_frame_er_element(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_aac_frame_render(uint64_t, uint64_t);
bool ff_aac_frame_output_spec(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_frame_lock_output(uint64_t, uint64_t, uint64_t);
bool ff_aac_frame_ready(uint64_t, uint64_t *);
bool ff_aac_frame_publish(uint64_t, uint64_t);
bool ff_aac_frame_clear(uint64_t);
bool ff_aac_frame_dual(uint64_t, uint64_t *, uint64_t *);
bool ff_aac_frame_copy_channel(uint64_t, uint64_t, uint64_t);
bool ff_aac_frame_adts(uint64_t);
bool ff_aac_frame_usac(uint64_t);
bool ff_aac_frame_extra(uint64_t);
bool ff_aac_frame_mono(uint64_t, uint64_t);
bool ff_aac_frame_open(uint64_t);
bool ff_aac_frame_latm_mux(uint64_t, uint64_t *);
bool ff_aac_frame_latm_config(uint64_t, uint64_t *, uint64_t *);
bool ff_aac_frame_latm_initialize(uint64_t);
bool ff_aac_frame_clear_got(uint64_t);
bool ff_aac_synth_lookup(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_aac_synth_missing(uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_couple(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_predict(uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_shape(uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_window(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_update(uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_replicate(uint64_t, uint64_t, uint64_t);
bool ff_aac_synth_finish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_aac_stream_bits(uint64_t, uint64_t, uint64_t *);
bool ff_aac_stream_skip(uint64_t, uint64_t);
bool ff_aac_stream_info(uint64_t, uint64_t);
bool ff_aac_stream_sections(uint64_t);
bool ff_aac_stream_scalefactors(uint64_t, uint64_t);
bool ff_aac_stream_dequant(uint64_t);
bool ff_aac_stream_window_mode(uint64_t, uint64_t *);
bool ff_aac_stream_pulse(uint64_t);
bool ff_aac_stream_set_tns(uint64_t, uint64_t);
bool ff_aac_stream_tns(uint64_t);
bool ff_aac_stream_warning(uint64_t, uint64_t);
bool ff_aac_stream_spectrum(uint64_t, uint64_t);
bool ff_aac_stream_predict(uint64_t, uint64_t);
bool ff_aac_stream_reset(uint64_t);
bool ff_aac_pair_share_window(uint64_t, uint64_t *);
bool ff_aac_pair_ltp(uint64_t, uint64_t);
bool ff_aac_pair_read_mask(uint64_t, uint64_t *);
bool ff_aac_pair_single(uint64_t, uint64_t, uint64_t);
bool ff_aac_pair_mid_side(uint64_t);
bool ff_aac_pair_intensity(uint64_t, uint64_t);
#endif
