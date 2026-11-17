/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vive_game_ima_packet(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_game_ima_header(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_game_ima_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *, uint64_t *);
bool vive_game_hvqm_packet(const uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *);
bool vive_game_hvqm_plane(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t *, uint64_t *);
