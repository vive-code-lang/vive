/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef TTA_FORMAT_EXPORTS_H
#define TTA_FORMAT_EXPORTS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
bool vive_tta_format_probe(const uint8_t *, size_t, uint64_t *);
bool vive_tta_format_header(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_tta_read_stream(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_tta_read_packet(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_tta_read_seek(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_new_stream(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_extradata(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_begin_table(uint64_t);
bool ff_vive_ttaf_size(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_add(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool ff_vive_ttaf_end_table(uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_publish_stream(uint64_t,uint64_t,uint64_t,uint64_t);
bool ff_vive_ttaf_tags(uint64_t);
bool ff_vive_ttaf_entry(uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_packet_time(uint64_t,uint64_t,uint64_t);
bool ff_vive_ttaf_find(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *,uint64_t *);
bool ff_vive_ttaf_seek_pos(uint64_t,uint64_t,uint64_t *);
#endif
