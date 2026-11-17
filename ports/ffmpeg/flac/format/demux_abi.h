/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FLAC_DEMUX_ABI_H
#define VIVE_FLAC_DEMUX_ABI_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_flac_demux_probe(const uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_flac_demux_read_header(uint64_t);
bool vive_flac_demux_block(uint64_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_demux_seek(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_flac_demux_read_timestamp(uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_flac_demux_close(uint64_t);
#endif

typedef bool FlacInAction(uint64_t);
FlacInAction ff_vfd_stream_new, ff_vfd_release_block, ff_vfd_keep_info, ff_vfd_picture,
             ff_vfd_updated, ff_vfd_replaygain, ff_vfd_unref, ff_vfd_close_parser, ff_vfd_close_context;
typedef bool FlacInSet(uint64_t, uint64_t);
FlacInSet ff_vfd_rate, ff_vfd_duration, ff_vfd_read_block, ff_vfd_warning,
          ff_vfd_install_mask, ff_vfd_set_error;
typedef bool FlacInGet(uint64_t, uint64_t *);
FlacInGet ff_vfd_marker, ff_vfd_eof, ff_vfd_header_word, ff_vfd_comments, ff_vfd_mark_table,
          ff_vfd_index_count, ff_vfd_tell, ff_vfd_has_context, ff_vfd_new_context,
          ff_vfd_copy_params, ff_vfd_new_parser;
typedef bool FlacInGetPair(uint64_t, uint64_t *, uint64_t *);
FlacInGetPair ff_vfd_channel_mask, ff_vfd_seek_flags, ff_vfd_read_packet;
typedef bool FlacInLookup(uint64_t, uint64_t, uint64_t *);
FlacInLookup ff_vfd_skip, ff_vfd_seek_to, ff_vfd_get_position;
bool ff_vfd_chapter(uint64_t, uint64_t, uint64_t, const uint8_t *, size_t);
bool ff_vfd_apply_block(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vfd_add_index(uint64_t, uint64_t, uint64_t);
bool ff_vfd_set_position(uint64_t, uint64_t, uint64_t);
bool ff_vfd_find_index(uint64_t, uint64_t, uint64_t, uint64_t *);
bool ff_vfd_parse_packet(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
#endif
