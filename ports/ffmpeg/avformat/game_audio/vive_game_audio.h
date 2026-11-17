/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_GAME_AUDIO_H
#define VIVE_GAME_AUDIO_H
#include "vive_psx.h"

PsxProbe vive_msf_probe, vive_musx_probe, vive_genh_probe, vive_rsd_probe;
PsxHeader vive_msf_header, vive_musx_header, vive_genh_header, vive_rsd_header;
PsxPacket vive_msf_packet, vive_game_block_packet, vive_genh_packet, vive_rsd_packet;

bool ff_vive_game_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_game_layout(uint64_t, uint64_t);
bool ff_vive_game_bits(uint64_t, uint64_t);
bool ff_vive_game_unsupported(uint64_t, uint64_t, uint64_t);
bool ff_vive_game_extra(uint64_t, uint64_t);
bool ff_vive_game_extra16le(uint64_t, uint64_t, uint64_t);
bool ff_vive_game_extra8(uint64_t, uint64_t, uint64_t *);
bool ff_vive_game_extra32be(uint64_t, uint64_t, uint64_t *);
bool ff_vive_game_extra_read(uint64_t, uint64_t, uint64_t);
bool ff_vive_game_packet_byte(uint64_t, uint64_t);
bool ff_vive_game_read8(uint64_t, uint64_t *);
bool ff_vive_game_set_tag(uint64_t, uint64_t);
bool ff_vive_game_get_tag(uint64_t, uint64_t *);
bool ff_vive_game_take_extra(uint64_t, uint64_t);
bool ff_vive_game_packet_duration(uint64_t, uint64_t);
bool ff_vive_game_packet_first(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_rsd_report(uint64_t, uint64_t, uint64_t);
bool ff_vive_rsd_save_end(uint64_t, uint64_t);
bool ff_vive_rsd_end(uint64_t, uint64_t *);
bool ff_vive_genh_save(uint64_t, uint64_t, uint64_t);
bool ff_vive_genh_load(uint64_t, uint64_t *, uint64_t *);
#endif
