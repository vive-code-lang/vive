/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_OGG_MUX_PACKETS_H
#define VIVE_FFMPEG_OGG_MUX_PACKETS_H
#include "pages_abi.h"
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_mux_header(uint64_t, uint64_t, uint64_t *);
bool vive_ogg_mux_flush(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_mux_packet(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vive_om_stream(uint64_t, uint64_t, uint64_t *);
bool ff_vive_om_header_size(uint64_t, uint64_t, uint64_t *);
bool ff_vive_om_buffer_header(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_om_bos(uint64_t);
bool ff_vive_om_start(uint64_t, uint64_t);
bool ff_vive_om_pending(uint64_t, uint64_t *);
bool ff_vive_om_packet_fields(uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                             uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool ff_vive_om_packet_start(uint64_t, uint64_t, uint64_t);
bool ff_vive_om_sent(uint64_t, uint64_t);
bool ff_vive_om_reinitialize(uint64_t, uint64_t *);
bool ff_vive_om_metadata(uint64_t, uint64_t *);
bool ff_vive_om_warning(uint64_t, uint64_t);
bool ff_vive_om_failed(uint64_t, uint64_t);
#endif
