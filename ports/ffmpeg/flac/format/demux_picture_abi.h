/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLAC_INPUT_PICTURE_ABI_H
#define VIVE_FLAC_INPUT_PICTURE_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_flac_demux_picture(uint64_t);
bool vive_flac_demux_picture_layout(uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
#endif
bool ff_vfp_mime(uint64_t, const uint8_t *, size_t, uint64_t *, uint64_t *);
bool ff_vfp_unknown(uint64_t, const uint8_t *, size_t);
bool ff_vfp_report(uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vfp_fields(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool ff_vfp_inspect(uint64_t, uint64_t *);
bool ff_vfp_adopt(uint64_t);
bool ff_vfp_allocate(uint64_t);
bool ff_vfp_copy_payload(uint64_t);
bool ff_vfp_read_tail(uint64_t);
bool ff_vfp_pad(uint64_t, uint64_t *);
bool ff_vfp_mark_png(uint64_t);
bool ff_vfp_attach(uint64_t);
#endif
