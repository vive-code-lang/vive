/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PSX_H
#define VIVE_PSX_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef bool PsxProbe(const uint8_t *, size_t, uint64_t *);
typedef bool PsxHeader(uint64_t);
typedef bool PsxPacket(uint64_t, uint64_t *);
typedef bool PsxSeek(uint64_t, uint64_t, uint64_t *);

PsxProbe vive_ads_probe, vive_vag_probe, vive_svag_probe, vive_svs_probe,
         vive_xvag_probe, vive_vpk_probe;
PsxHeader vive_ads_header, vive_vag_header, vive_svag_header, vive_svs_header,
          vive_xvag_header, vive_vpk_header;
PsxPacket vive_psx_block_packet, vive_ads_packet, vive_svs_packet, vive_vpk_packet;
PsxSeek vive_vpk_seek;

bool ff_vive_psx_new_audio(uint64_t);
bool ff_vive_psx_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_psx_duration(uint64_t, uint64_t);
bool ff_vive_psx_stereo(uint64_t);
bool ff_vive_psx_start_time(uint64_t, uint64_t);
bool ff_vive_psx_frame_samples(uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_raw_parser(uint64_t);
bool ff_vive_psx_unknown_codec(uint64_t, uint64_t);
bool ff_vive_psx_channel_limit(uint64_t *);
bool ff_vive_psx_size(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_psx_read32(uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_read16be(uint64_t, uint64_t *);
bool ff_vive_psx_skip(uint64_t, uint64_t);
bool ff_vive_psx_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_tell(uint64_t, uint64_t *);
bool ff_vive_psx_stream_block(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_psx_get_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_packet_stream(uint64_t, uint64_t);
bool ff_vive_psx_clear_corrupt(uint64_t);
bool ff_vive_psx_eof(uint64_t, uint64_t *);
bool ff_vive_psx_eof_status(uint64_t *);
bool ff_vive_psx_new_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_fill_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_psx_packet_pos(uint64_t, uint64_t);
bool ff_vive_psx_update_dts(uint64_t, uint64_t);
bool ff_vive_vpk_layout(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_vpk_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_vpk_block(uint64_t, uint64_t);

#endif
