/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool vive_game_audio_packet(uint64_t size, uint64_t channels, uint64_t mode,
                            uint64_t *samples, uint64_t *used);
bool vive_game_audio_plane(const uint8_t *src, size_t size, uint8_t *dst, size_t bytes,
                           uint64_t channels, uint64_t lane, uint64_t mode, uint64_t big,
                           uint64_t count, uint64_t history, uint64_t prior,
                           uint64_t *last, uint64_t *following);
