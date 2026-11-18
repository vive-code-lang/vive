/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_MPA_DEMUX_API_H
#define VIVE_MPA_DEMUX_API_H
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

bool vive_mpa_demux_probe(uint64_t writer, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mpa_demux_open(uint64_t writer, uint64_t, uint8_t *, size_t, uint64_t *);
bool vive_mpa_demux_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mpa_demux_seek(uint64_t writer, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint8_t *, size_t, uint64_t *);

bool ff_vive_mpa_demux_start(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mpa_demux_id3v1(uint64_t);
bool ff_vive_mpa_demux_filesize(uint64_t, uint64_t *);
bool ff_vive_mpa_demux_remember_size(uint64_t, uint64_t);
bool ff_vive_mpa_demux_tags(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpa_demux_gain(uint64_t, uint64_t *);
bool ff_vive_mpa_demux_seekback(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpa_demux_tell(uint64_t, uint64_t *);
bool ff_vive_mpa_demux_jump(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpa_demux_word(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_mpa_demux_log(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_mpa_demux_indices(uint64_t, uint64_t *);
bool ff_vive_mpa_demux_offset(uint64_t, uint64_t, uint64_t);
bool ff_vive_mpa_demux_packet(uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpa_demux_index(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_mpa_demux_scale(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_mpa_demux_dts(uint64_t, uint64_t);
#endif
