/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OGG_MUX_STREAMS_H
#define VIVE_FFMPEG_OGG_MUX_STREAMS_H
#include "pages_abi.h"
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_mux_stream_xiph_prefix(uint64_t, uint8_t *, size_t);
bool vive_ogg_mux_stream_theora_info(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *,
                                     uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_mux_stream_init(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_mux_stream_close(uint64_t, uint64_t);
#endif
bool ff_vive_os_state(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_os_rate(uint64_t, uint64_t, uint64_t);
bool ff_vive_os_own(uint64_t, uint64_t *);
bool ff_vive_os_clear(uint64_t);
bool ff_vive_os_release(uint64_t, uint64_t);
bool ff_vive_os_random(uint64_t *);
bool ff_vive_os_serial(uint64_t, uint64_t, uint64_t *);
bool ff_vive_os_prepare(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vive_os_build(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_os_split(uint64_t, uint64_t, uint64_t *);
bool ff_vive_os_xiph_comment(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_os_theora(uint64_t, uint64_t, uint64_t *);
bool ff_vive_os_log(uint64_t, uint64_t, uint64_t);
#endif
