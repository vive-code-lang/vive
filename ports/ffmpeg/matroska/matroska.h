/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MATROSKA_H
#define VIVE_MATROSKA_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

bool vive_mkv_open(const uint8_t *src, size_t bytes, uint64_t *segment_end,
                   uint64_t *tracks_start, uint64_t *tracks_end, uint64_t *scale_ns,
                   uint64_t *media_start, uint64_t *duration_width, uint64_t *duration_bits);
bool vive_mkv_select(const uint8_t *src, size_t bytes, uint64_t tracks_start, uint64_t tracks_end,
                     uint64_t *video, uint64_t *audio);
bool vive_mkv_track(const uint8_t *src, size_t bytes, uint64_t cursor, uint64_t tracks_end,
                    uint64_t *next, uint64_t *number, uint64_t *kind, uint64_t *first,
                    uint64_t *second, uint64_t *private_at, uint64_t *private_len, uint64_t *default_ns,
                    uint64_t *allow_lacing, uint64_t *codec, uint64_t *bit_depth,
                    uint64_t *init_at, uint64_t *init_len);
/* CodecDelay, rounded Segment ticks and initial decoder sample skip. */
bool vive_mkv_track_delay(const uint8_t *src, size_t bytes, uint64_t cursor, uint64_t track_end,
                          uint64_t scale_ns, uint64_t rate, uint64_t *delay_ns,
                          uint64_t *delay_ticks, uint64_t *skip_samples);
bool vive_mkv_track_timing(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_packet(const uint8_t *src, size_t bytes, uint64_t segment_end, uint64_t cursor,
                     uint64_t cluster_end, uint64_t cluster_time, uint64_t video, uint64_t audio,
                     uint64_t tracks_start, uint64_t tracks_end, uint64_t all_tracks, uint64_t *next, uint64_t *bound,
                     uint64_t *base, uint64_t *track, uint64_t *pts, uint64_t *key, uint64_t *block_at,
                     uint64_t *payload_at, uint64_t *payload_end, uint64_t *block_duration, uint64_t *lace_mode);
bool vive_mkv_laces(const uint8_t *src, size_t bytes, uint64_t start, uint64_t end, uint64_t mode,
                    uint64_t channels, uint64_t allow_lacing, uint64_t pts, uint64_t block_duration,
                    uint64_t default_ns, uint64_t scale_ns, uint8_t *table, size_t capacity,
                    uint64_t *count);

bool vive_mkv_laced_frames(const uint8_t *src, size_t bytes, uint64_t start, uint64_t end,
                           uint64_t mode, uint64_t channels, uint64_t allow, uint64_t time,
                           uint64_t duration, uint64_t default_ns, uint64_t scale_ns,
                           uint64_t delay_ticks, uint8_t *table, size_t capacity, uint64_t *count);
bool vive_mkv_m4v_picture(const uint8_t *src, size_t bytes, uint64_t at, uint64_t size, uint64_t *kind);
bool vive_mkv_m4v_copy(const uint8_t *src, size_t bytes, uint64_t at, uint64_t size,
                       uint64_t private_at, uint64_t private_len, uint64_t key, uint64_t started,
                       uint64_t mode, uint64_t *emit, uint64_t *prefix);

bool vive_mkv_data_copy(const uint8_t *src, size_t bytes, uint64_t pos, uint64_t size,
                        uint64_t private_at, uint64_t private_len, uint64_t key, uint64_t started,
                        uint64_t codec, uint64_t *emit);

bool vive_mkv_m4v_views(const uint8_t *, size_t, const uint8_t *, size_t,
                        uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *);
bool vive_mkv_data_views(const uint8_t *, size_t, const uint8_t *, size_t,
                         uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t *);

enum ViveMkvCodec {
    VIVE_MKV_MPEG4 = 1, VIVE_MKV_PCM_S16LE = 2, VIVE_MKV_H264 = 3, VIVE_MKV_FLAC = 4,
    VIVE_MKV_FFV1 = 5, VIVE_MKV_AAC = 6, VIVE_MKV_OPUS = 7
};

struct ViveMkvVisitor {
    bool (*header)(void *context, const uint64_t header[7], const uint64_t selected[2]);
    bool (*track)(void *context, const uint64_t track[18]);
    bool (*frame)(void *context, const uint64_t block[12], const uint64_t frame[8]);
};
/* Visit checked, borrowed spans in file order. NULL means success. */
const char *vive_mkv_visit(const uint8_t *src, size_t size, const struct ViveMkvVisitor *visitor,
                           void *context);
const char *vive_mkv_visit_all(const uint8_t *src, size_t size, const struct ViveMkvVisitor *visitor,
                               void *context);

struct ViveMkvBorrowVisitor {
    bool (*header)(void *ctx, const uint8_t *metadata, size_t bytes, const uint64_t header[7],
                   const uint64_t selected[2]);
    bool (*track)(void *ctx, const uint64_t track[18]);
    bool (*frame)(void *ctx, const uint8_t *payload, size_t size, const uint64_t block[12],
                  const uint64_t frame[8]);
};
/* At block[11] is signed DiscardPadding in nanoseconds. Frame words 4, 5 and
   6 give leading samples, trailing samples and presence of skip side data.
   Track words 16..17 report SeekPreRoll in ns and samples. Frame word 7 is
   the Opus packet's coded duration on its 48 kHz clock, before either trim. */
/* Header metadata remains valid until the visitor returns. A frame borrow ends with its callback.
   Offsets in callback records always refer to the physical input stream. */
const char *vive_mkv_visit_borrowed(const uint8_t *src, size_t size, bool all,
                                    const struct ViveMkvBorrowVisitor *visitor, void *ctx);
const char *vive_mkv_visit_stream(FILE *source, bool all, const struct ViveMkvBorrowVisitor *visitor,
                                  void *ctx);
#endif
