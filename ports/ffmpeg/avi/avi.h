/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_AVI_H
#define VIVE_AVI_H
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

enum { AVI_VIDEO=1, AVI_AUDIO=2, AVI_TRACKS=100 };
struct AviBytes { uint8_t *data; size_t size; };
struct AviTrack {
    uint64_t kind, codec, scale, rate, start, unit, clock, width, height, extra, channels, hz, depth;
    struct AviBytes strh, strf, vprp, strn;
    size_t *keys, key_count, key_capacity;
};
struct AviPacket {
    uint64_t header, pos, chunk_size, size, dts, duration;
    unsigned tag, stream;
    bool key, indexed, index_key;
};
struct AviFile {
    struct AviBytes avih, info;
    struct AviTrack track[AVI_TRACKS];
    size_t streams, packets, packet_capacity, segments, idx1, masters, leaves;
    struct AviPacket *packet;
    bool opened, seekable;
    uint64_t payload_bytes_read, file_size;
};
typedef bool AviBegin(void *, const struct AviFile *);
typedef bool AviSink(void *, const struct AviFile *, const struct AviPacket *, const uint8_t *);
const char *avi_read(FILE *, struct AviFile *, AviBegin *, AviSink *, void *);
const char *avi_load_index(FILE *, struct AviFile *);
void avi_clear(struct AviFile *);
/* Seek selects the indexed key at or before a timestamp in this stream's units. */
const struct AviPacket *avi_seek(FILE *, const struct AviFile *, unsigned stream, uint64_t timestamp);
const struct AviPacket *avi_seek_us(FILE *, const struct AviFile *, unsigned stream, uint64_t us);
struct AviWriter;
struct AviWriter *avi_writer_new(FILE *, bool seekable, uint64_t segment_bytes, uint32_t header_padding);
bool avi_writer_index(struct AviWriter *, const struct AviFile *);
bool avi_writer_begin(void *, const struct AviFile *);
bool avi_writer_packet(void *, const struct AviFile *, const struct AviPacket *, const uint8_t *);
bool avi_writer_end(struct AviWriter *);
void avi_writer_free(struct AviWriter *);
bool vive_avi_requested(int argc, char **argv);
int vive_avi_command(int argc, char **argv);
#endif
