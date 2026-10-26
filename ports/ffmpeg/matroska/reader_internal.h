/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MKV_READER_INTERNAL_H
#define VIVE_MKV_READER_INTERNAL_H
#include "matroska.h"

struct MkvTrack { uint64_t number, pcm_channels, default_ns, lacing, rate, delay_ticks, pending_skip, codec; };
struct MkvReader {
    const struct ViveMkvBorrowVisitor *visitor;
    void *ctx;
    bool all;
    uint64_t header[7], selected[2];
    struct MkvTrack tracks[64];
    size_t track_count;
};
const char *mkv_read_metadata(struct MkvReader *, const uint8_t *, size_t, bool prefix);
const char *mkv_deliver_block(struct MkvReader *, const uint8_t *, size_t, uint64_t origin,
                              const uint64_t block[12]);

bool vive_mkv_open_prefix(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                          uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_head_need(const uint8_t *, size_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_stream_plan(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_stream_time(const uint8_t *, size_t, uint64_t *);
bool vive_mkv_stream_end(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_mkv_block_detail(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                           uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_packet_detail(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_lace_trim(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_mkv_pick(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                   uint64_t, uint64_t, uint64_t *);
#endif
