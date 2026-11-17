/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FFMPEG_VIVE_PROMPEG_H
#define FFMPEG_VIVE_PROMPEG_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prompeg_packet(uint64_t, const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_prompeg_storage(uint64_t, uint64_t, uint64_t *);
bool vive_url_prompeg_write(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_prompeg_report(uint64_t, uint64_t);
bool ff_vive_prompeg_dispatch(uint64_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool ff_vive_prompeg_submit(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_prompeg_allocate(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_prompeg_entropy(uint64_t *);
bool vive_url_prompeg_open(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_url_prompeg_close(uint64_t);
bool ff_vive_prompeg_ttl(uint64_t, uint64_t);
bool ff_vive_prompeg_open(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vive_prompeg_finish(uint64_t);
bool ff_vive_prompeg_options(uint64_t);
bool ff_vive_prompeg_close(uint64_t, uint64_t);
bool ff_vive_prompeg_release(uint64_t);
#endif
