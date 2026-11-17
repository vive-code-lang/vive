/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_CODECINFO_ABI_H
#define VIVE_FFMPEG_DEMUX_CODECINFO_ABI_H
#include "extradata_abi.h"
#include "open_abi.h"

bool vive_demux_codec_reason(uint64_t, uint64_t *);

bool ff_vive_ci_codec(uint64_t stream, uint64_t *id, uint64_t *kind);
bool ff_vive_ci_audio(uint64_t stream, uint64_t *frame, uint64_t *fmt, uint64_t *hz, uint64_t *channels);
bool ff_vive_ci_video(uint64_t stream, uint64_t *width, uint64_t *fmt, uint64_t *sar, uint64_t *par_sar);
bool ff_vive_ci_info(uint64_t stream, uint64_t *found, uint64_t *decoded, uint64_t *frames);
bool ff_vive_ci_par_id(uint64_t stream, uint64_t *id);
bool ff_vive_ci_found(uint64_t stream, uint64_t found);
bool ff_vive_ci_allocate(uint64_t *frame);
bool ff_vive_ci_free(uint64_t frame);
bool ff_vive_ci_packet(uint64_t packet, uint64_t *size, uint64_t *data);
bool ff_vive_ci_whitelist(uint64_t context, uint64_t *ptr);
bool ff_vive_ci_option(uint64_t job, uint64_t key, uint64_t whitelist);
bool ff_vive_ci_open(uint64_t job, uint64_t stream, uint64_t codec, uint64_t *status);
bool ff_vive_ci_options(uint64_t job);
bool ff_vive_ci_skip_cap(uint64_t stream, uint64_t *yes);
bool ff_vive_ci_skip(uint64_t stream, uint64_t *previous);
bool ff_vive_ci_skipping(uint64_t stream, uint64_t value);
bool ff_vive_ci_delay(uint64_t stream, uint64_t *known);
bool ff_vive_ci_channel_conf(uint64_t stream, uint64_t *caps);
bool ff_vive_ci_send(uint64_t stream, uint64_t packet, uint64_t *status);
bool ff_vive_ci_receive(uint64_t stream, uint64_t frame, uint64_t *status);
bool ff_vive_ci_subtitle(uint64_t job, uint64_t stream, uint64_t packet, uint64_t *status, uint64_t *got);
bool ff_vive_ci_subtitle_free(uint64_t job);
bool ff_vive_ci_decoded(uint64_t stream);
#endif
