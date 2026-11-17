/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_AVC_SLICE_CONTEXT_H
#define VIVE_FFMPEG_AVC_SLICE_CONTEXT_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_avc_context_header(uint64_t, uint64_t, uint64_t *);
bool vive_avc_context_parameters(uint64_t, uint64_t, uint64_t *);
bool vive_avc_slice_formats(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t, uint64_t *, uint64_t *);
bool vive_avc_slice_dimensions(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
    uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
#endif
bool vvactx_aspect(uint64_t);
bool vvactx_header_inputs(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
    uint64_t *, uint64_t *, uint64_t *);
bool vvactx_frame_rate(uint64_t, uint64_t, uint64_t);
bool vvactx_release_tables(uint64_t);
bool vvactx_interlace(uint64_t, uint64_t, uint64_t);
bool vvactx_scans(uint64_t);
bool vvactx_alloc_tables(uint64_t, uint64_t *);
bool vvactx_codec_state(uint64_t, uint64_t, uint64_t, uint64_t);
bool vvactx_dsp(uint64_t, uint64_t, uint64_t);
bool vvactx_bind_slice(uint64_t, uint64_t, uint64_t);
bool vvactx_init_slice(uint64_t, uint64_t);
bool vvactx_initialized(uint64_t, uint64_t);
bool vvactx_diagnostic(uint64_t, uint64_t);
bool vvactx_replace_pps(uint64_t);
bool vvactx_activate_sps(uint64_t, uint64_t *);
bool vvactx_sequence(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvactx_active(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvactx_public_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t
    *);
bool vvactx_choose_format(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vvactx_aspect_changed(uint64_t, uint64_t *);
bool vvactx_publish_profile(uint64_t);
bool vvactx_publish_grid(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool vvactx_crop(uint64_t);
bool vvactx_color_state(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vvactx_color_range(uint64_t, uint64_t);
bool vvactx_color_description(uint64_t);
bool vvactx_alt_transfer(uint64_t, uint64_t *, uint64_t *);
bool vvactx_color_transfer(uint64_t, uint64_t);
bool vvactx_chroma_location(uint64_t);
bool vvactx_primary_slice(uint64_t, uint64_t);
bool vvactx_flush(uint64_t);
bool vvactx_set_format(uint64_t, uint64_t);
#endif
