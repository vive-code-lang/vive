/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WV_FILE_EXPORTS_H
#define VIVE_WV_FILE_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_wv_file_probe(const uint8_t *, size_t, uint64_t *);
bool vive_wv_file_block(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_file_parameters(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wv_file_cookie(uint8_t *, size_t, uint64_t);
bool vive_wv_file_packet_prefix(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
bool vive_wv_file_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_file_read(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wv_file_close(uint64_t);

bool ff_vive_wvf_position(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wvf_fetch(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                       uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wvf_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wvf_log(uint64_t, uint64_t, uint64_t);
bool ff_vive_wvf_skip(uint64_t, uint64_t);
bool ff_vive_wvf_reserve(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wvf_payload(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wvf_parameters(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wvf_stream(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_wvf_layout(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wvf_speakers(uint64_t, uint64_t);
bool ff_vive_wvf_channels(uint64_t, uint64_t);
bool ff_vive_wvf_saved(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wvf_tags(uint64_t, uint64_t *);
bool ff_vive_wvf_id3(uint64_t);
bool ff_vive_wvf_restore(uint64_t, uint64_t);
bool ff_vive_wvf_park(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wvf_recover(uint64_t);
bool ff_vive_wvf_discard_saved(uint64_t);
bool ff_vive_wvf_release(uint64_t);
bool ff_vive_wvf_return(uint64_t);
bool ff_vive_wvf_publish(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif
