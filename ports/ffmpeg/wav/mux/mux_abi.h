/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_WAV_MUX_ABI_H
#define VIVE_WAV_MUX_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_wm_peak(uint64_t, uint64_t *);
bool ff_vive_wm_rf64(uint64_t, uint64_t *);
bool ff_vive_wm_bext(uint64_t, uint64_t *);
bool ff_vive_wm_context(uint64_t, uint64_t *);
bool ff_vive_wm_stream(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wm_seekable(uint64_t, uint64_t *);
bool ff_vive_wm_put32(uint64_t, uint64_t);
bool ff_vive_wm_put64(uint64_t, uint64_t);
bool ff_vive_wm_zero(uint64_t, uint64_t);
bool ff_vive_wm_tell(uint64_t, uint64_t *);
bool ff_vive_wm_seek(uint64_t, uint64_t);
bool ff_vive_wm_start(uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_wm_end(uint64_t, uint64_t);
bool ff_vive_wm_write_format(uint64_t, uint64_t *);
bool ff_vive_wm_unsupported(uint64_t);
bool ff_vive_wm_set_ds64(uint64_t, uint64_t);
bool ff_vive_wm_set_fact(uint64_t, uint64_t);
bool ff_vive_wm_set_data(uint64_t, uint64_t);
bool ff_vive_wm_timebase(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wm_clocks(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wm_set_clocks(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_wm_info(uint64_t);
bool ff_vive_wm_init_peak(uint64_t, uint64_t *);
bool ff_vive_wm_scan_peak(uint64_t, uint64_t *);
bool ff_vive_wm_have_peak(uint64_t, uint64_t *);
bool ff_vive_wm_finish_peak(uint64_t, uint64_t *);
bool ff_vive_wm_write_payload(uint64_t);
bool ff_vive_wm_pkt_time(uint64_t, uint64_t *, uint64_t *);
bool ff_vive_wm_no_pts(uint64_t);
bool ff_vive_wm_data(uint64_t, uint64_t *);
bool ff_vive_wm_ds(uint64_t, uint64_t *);
bool ff_vive_wm_fact(uint64_t, uint64_t *);
bool ff_vive_wm_timeline(uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_wm_oversized(uint64_t, uint64_t);
bool vive_wav_mux_header(uint64_t, uint64_t, uint64_t *);
bool vive_wav_mux_packet(uint64_t, uint64_t *);
bool vive_wav_mux_trailer(uint64_t, uint64_t *);
#endif
