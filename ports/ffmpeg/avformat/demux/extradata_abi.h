/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_EXTRADATA_ABI_H
#define VIVE_FFMPEG_DEMUX_EXTRADATA_ABI_H
#include <stdbool.h>
#include <stdint.h>

bool vive_demux_extra_extract(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_demux_extra_parameters(uint64_t, uint64_t, uint64_t *);

bool ff_vive_xd_lookup(uint64_t *filter);
bool ff_vive_xd_ids(uint64_t filter, uint64_t *ids);
bool ff_vive_xd_id(uint64_t ids, uint64_t index, uint64_t *id);
bool ff_vive_xd_codec(uint64_t stream, uint64_t *id);
bool ff_vive_xd_bsf_free(uint64_t stream);
bool ff_vive_xd_bsf_alloc(uint64_t stream, uint64_t filter, uint64_t *status);
bool ff_vive_xd_copy_input(uint64_t stream, uint64_t *status);
bool ff_vive_xd_time_base(uint64_t stream);
bool ff_vive_xd_init(uint64_t stream, uint64_t *status);
bool ff_vive_xd_mark(uint64_t stream);
bool ff_vive_xd_state(uint64_t stream, uint64_t *ready, uint64_t *bsf);
bool ff_vive_xd_scratch(uint64_t context, uint64_t *packet);
bool ff_vive_xd_ref(uint64_t to, uint64_t from, uint64_t *status);
bool ff_vive_xd_unref(uint64_t packet);
bool ff_vive_xd_send(uint64_t filter, uint64_t packet, uint64_t *status);
bool ff_vive_xd_receive(uint64_t filter, uint64_t packet, uint64_t *status);
bool ff_vive_xd_attached(uint64_t stream, uint64_t *extra);
bool ff_vive_xd_sides(uint64_t packet, uint64_t *count);
bool ff_vive_xd_side(uint64_t packet, uint64_t index, uint64_t *kind);
bool ff_vive_xd_transfer(uint64_t stream, uint64_t packet, uint64_t index);
bool ff_vive_xd_errors(uint64_t *nomem, uint64_t *again, uint64_t *eof);
bool ff_vive_xd_par_alloc(uint64_t *par);
bool ff_vive_xd_par_copy(uint64_t to, uint64_t from, uint64_t *status);
bool ff_vive_xd_par_read(uint64_t par, uint64_t codec, uint64_t *status);
bool ff_vive_xd_par_free(uint64_t par);
bool ff_vive_xd_colors(uint64_t par, uint64_t *range, uint64_t *primaries, uint64_t *trc, uint64_t *space, uint64_t *chroma);
bool ff_vive_xd_range(uint64_t par, uint64_t range);
bool ff_vive_xd_color(uint64_t par, uint64_t primaries, uint64_t trc, uint64_t space);
bool ff_vive_xd_chroma(uint64_t par, uint64_t chroma);
#endif
