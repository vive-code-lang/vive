/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_PROBE_H
#define VIVE_PROBE_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define NO_TS INT64_MIN

enum Container { WAVE = 1, MATROSKA = 2, AIFF = 3 };
enum Codec { U8 = 1, S16LE, S24LE, S32LE, ALAW, MULAW, S16BE, S24BE, S32BE, MPEG4, AVC, FLAC, S8, F32BE, F64BE };
enum Section { PACKET, STREAM, CHAPTER, FORMAT, ERROR_SECTION, N_SECTIONS };
enum Writer { DEFAULT_WRITER, JSON_WRITER, COMPACT_WRITER, FLAT_WRITER, INI_WRITER, XML_WRITER };
enum Escape { RAW_ESCAPE, C_ESCAPE, CSV_ESCAPE };
struct Options {
    enum Writer writer;
    enum Escape escape;
    char separator;
    int optional;
    uint64_t writer_flags;
    uint64_t selector_kind,selector_ordinal;
    const char *path, *entries[N_SECTIONS], *tag_entries[3], *disposition_entries;
    bool section[N_SECTIONS], extra[4], show_entries, count, data, pipe;
};
struct Text { const uint8_t *data; size_t len; };
struct Tag { struct Text key, value; };
struct Tags { struct Tag *items; size_t count, capacity; };
struct Chapter { uint64_t id; int64_t start, end; struct Tags tags; };
struct Stream {
    enum Codec codec;
    uint64_t track, tag, first, second, mask, bits, default_ns, private_at, private_size;
    uint64_t time_num, time_den, packet_count, uid, flags, profile, level, anchors, sar_num, sar_den, fps_num, fps_den;
    uint64_t reorder, raw_bits, constraints, nal_width, chroma, max_block, frames;
    const char *layout_name;
    uint8_t dts_window[17 * 8];
    struct Tags tags;
    int64_t start, duration;
    bool video, window_started;
};
struct Packet {
    size_t stream;
    uint64_t pos, at, size, picture, samples;
    int64_t pts, dts, duration;
    bool key;
};
struct Probe {
    enum Container format;
    const uint8_t *bytes;
    size_t size;
    struct Stream streams[64];
    size_t stream_count;
    struct Packet *packets;
    size_t count, capacity;
    struct Chapter *chapters;
    size_t chapter_count, chapter_capacity;
    uint64_t chapter_rate;
    uint64_t scale, media_start, bit_rate, score, selected[2], tracks_cursor, tracks_end;
    struct Tags tags;
    int64_t duration_us, start_us;
    bool pipe, want_chapters, chapter_ids_ordered;
    int error_code;
};
const char *probe_media(struct Probe *p);
bool probe_aiff_tags(struct Probe *p,uint64_t end);
bool probe_wave_tags(struct Probe *p,uint64_t data_at,uint64_t *declared);
bool probe_mkv_info(struct Probe *p,uint64_t media);
bool probe_mkv_track_fields(struct Probe *p,struct Stream *s);
bool probe_mkv_chapters(struct Probe *p);
bool probe_wave_chapters(struct Probe *p,uint64_t data_at,uint64_t data_size);
bool probe_chapter_ends(struct Probe *p);
bool probe_mkv_collect_tags(struct Probe *p);
void probe_write_error(FILE *out,const struct Options *opts,int code,const char *message);
bool probe_write(FILE *out,const struct Probe *p,const struct Options *opts);
#endif
