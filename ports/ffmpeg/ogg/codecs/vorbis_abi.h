/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_OGG_VORBIS_H
#define VIVE_OGG_VORBIS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool ff_vive_vorbis_state(uint64_t ctx, uint64_t *present);
bool ff_vive_vorbis_open(uint64_t ctx, uint64_t *present);
bool ff_vive_vorbis_header_action(uint64_t ctx, uint64_t *action);
bool ff_vive_vorbis_unknown(uint64_t ctx);
bool ff_vive_vorbis_store_initial(uint64_t ctx, uint64_t slot, uint64_t *success);
bool ff_vive_vorbis_ident(uint64_t ctx, uint64_t *issue, uint64_t *channels, uint64_t *rate,
                          uint64_t *bitrate, uint64_t *small, uint64_t *large);
bool ff_vive_vorbis_log_ident(uint64_t ctx, uint64_t issue);
bool ff_vive_vorbis_set_ident(uint64_t ctx, uint64_t channels, uint64_t bitrate);
bool ff_vive_vorbis_rate(uint64_t ctx, uint64_t rate);
bool ff_vive_vorbis_blocks(uint64_t ctx, uint64_t small, uint64_t large);
bool ff_vive_vorbis_comments(uint64_t ctx, uint64_t offset, uint64_t amount, uint64_t *result);
bool ff_vive_vorbis_replaygain(uint64_t ctx, uint64_t *result);
bool ff_vive_vorbis_trim(uint64_t ctx);
bool ff_vive_vorbis_setup_state(uint64_t ctx, uint64_t *count, uint64_t *extra);
bool ff_vive_vorbis_extra_size(uint64_t ctx, uint64_t chain, uint64_t *size);
bool ff_vive_vorbis_allocate(uint64_t capacity, uint64_t *data);
bool ff_vive_vorbis_extra_write(uint64_t ctx, uint64_t chain, uint64_t raw, uint64_t capacity,
                                 uint64_t *used);
bool ff_vive_vorbis_extra_install(uint64_t ctx, uint64_t chain, uint64_t raw, uint64_t used);
bool ff_vive_vorbis_free(uint64_t raw);
bool ff_vive_vorbis_modes(uint64_t ctx, uint64_t *valid);
bool ff_vive_vorbis_free_slot(uint64_t ctx, uint64_t index);
bool ff_vive_vorbis_clear_sizes(uint64_t ctx);
bool ff_vive_vorbis_drop_extra(uint64_t ctx);
bool ff_vive_vorbis_replace_store(uint64_t ctx, uint64_t index, uint64_t *result);
bool ff_vive_vorbis_has_all(uint64_t ctx, uint64_t *ready);
bool ff_vive_vorbis_corrupt(uint64_t ctx);
bool ff_vive_vorbis_install_anchor(uint64_t ctx, uint64_t pts, uint64_t start, uint64_t duration);
bool ff_vive_vorbis_set_duration(uint64_t ctx, uint64_t duration);
bool ff_vive_vorbis_anchor(uint64_t ctx, uint64_t *active, uint64_t *anchor, uint64_t *corrupt,
                           uint64_t *comments, uint64_t *carry, uint64_t *origin, uint64_t *length);
bool ff_vive_vorbis_frame(uint64_t ctx, uint64_t carry, uint64_t *duration, uint64_t *flags);
bool ff_vive_vorbis_final(uint64_t ctx);
bool vive_ogg_vorbis_cleanup_cb(uint64_t, uint64_t);
bool vive_ogg_vorbis_header_cb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_vorbis_packet_cb(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

#ifndef VIVE_FFMPEG_HOST_PROTOTYPES_ONLY
bool vive_ogg_vorbis_ident(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_vorbis_comment_trim(uint8_t *, size_t, uint64_t *);
bool vive_ogg_vorbis_modes(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_frame(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_anchor(const uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *);
bool vive_ogg_vorbis_final(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_ogg_vorbis_extra_size(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_ogg_vorbis_extra(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                           const uint8_t *, size_t, uint64_t, uint64_t *);
#endif

#endif
