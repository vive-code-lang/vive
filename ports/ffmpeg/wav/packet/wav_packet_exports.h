/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAVE_PACKET_EXPORTS_H
#define VIVE_WAVE_PACKET_EXPORTS_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
bool vive_wav_registered_packet_check(uint64_t, uint64_t *);
bool vive_wav_registered_packet(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);
bool vive_wav_registered_seek(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4, uint64_t *result);

bool ff_vive_wav_tracks(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_burst(uint64_t, uint64_t, uint64_t *);
bool ff_vive_wav_clocks(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_smv_state(uint64_t, uint64_t, uint64_t);
bool ff_vive_wav_video_shape(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_smv_enter(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_smv_size(uint64_t, uint64_t *);
bool ff_vive_smv_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_smv_restore(uint64_t, uint64_t);
bool ff_vive_wav_packet_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_packet_pos(uint64_t, uint64_t *);
bool ff_vive_wav_packet_eof(uint64_t, uint64_t *);
bool ff_vive_wav_next_guid(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_packet_skip(uint64_t, uint64_t);
bool ff_vive_wav_next_riff(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wav_packet_end(uint64_t, uint64_t);
bool ff_vive_packet_read(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_packet_publish(uint64_t, uint64_t, uint64_t);
bool ff_vive_wav_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_set_block(uint64_t, uint64_t);
bool ff_vive_wav_seek_ids(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wav_pcm_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
