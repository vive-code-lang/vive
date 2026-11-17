/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CAF_PACKETS_ABI_H
#define VIVE_FFMPEG_CAF_PACKETS_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_caf_packet_read_table(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_caf_packet_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_caf_packet_seek(uint64_t, uint64_t, uint64_t, uint64_t *);

bool ff_vive_caf_pk_tell(uint64_t, uint64_t *);
bool ff_vive_caf_pk_seek(uint64_t, uint64_t, uint64_t *);
bool ff_vive_caf_pk_eof(uint64_t, uint64_t *);
bool ff_vive_caf_pk_get8(uint64_t, uint64_t *);
bool ff_vive_caf_pk_get32(uint64_t, uint64_t *);
bool ff_vive_caf_pk_get64(uint64_t, uint64_t *);
bool ff_vive_caf_pk_geometry(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_caf_pk_clock(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_caf_pk_totals(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_caf_pk_frames(uint64_t, uint64_t);
bool ff_vive_caf_pk_padding(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_caf_pk_cookie16(uint64_t, uint64_t, uint64_t);
bool ff_vive_caf_pk_duration(uint64_t, uint64_t);
bool ff_vive_caf_pk_index_add(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_caf_pk_index_find(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_caf_pk_entry(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_caf_pk_bad_table(uint64_t);
bool ff_vive_caf_pk_table_done(uint64_t, uint64_t, uint64_t);
bool ff_vive_caf_pk_get_packet(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_caf_pk_skip_samples(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_caf_pk_publish(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_caf_pk_cursor(uint64_t, uint64_t, uint64_t);
#endif
