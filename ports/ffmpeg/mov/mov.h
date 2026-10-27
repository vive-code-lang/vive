/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_MOV_H
#define VIVE_MOV_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

enum { MOV_AVC=1, MOV_AAC=2, MOV_TRACKS=32 };
struct MovView { const uint8_t *data; size_t size; };
struct MovExtent { uint64_t start, end; };
struct MovTrack {
    unsigned id,codec,scale,width,height,rate,channels,rate_index,layout,nal_length;
    struct MovView entry,config,trak,stts,ctts,stsc,sizes,offsets,stss,elst;
    bool compact,wide;
    uint64_t duration, default_duration,default_size,default_flags,fragment_clock;
    int64_t shift, empty_ticks, media_start, audio_seek_offset;
    uint64_t edit_duration;
    unsigned edit_count;
    size_t *sample_index, sample_count;
};
struct MovPacket {
    size_t stream;
    uint64_t position,size;
    int64_t dts,pts;
    uint64_t duration,skip_start,skip_end;
    bool key,discard,fragment_cts,corrupt;
};
struct MovFile {
    struct MovTrack track[MOV_TRACKS];
    size_t tracks, packets, capacity, fragments;
    struct MovPacket *packet;
    struct MovExtent *media;
    size_t spans;
    uint8_t *moov;
    size_t moov_size;
    unsigned scale;
    bool seekable, strict;
    const char *media_warning;
};
typedef bool MovBegin(void *,const struct MovFile *);
typedef bool MovSink(void *,const struct MovFile *,const struct MovPacket *,const uint8_t *);
const char *mov_read(FILE *, struct MovFile *, MovBegin *, MovSink *, void *);
void mov_clear(struct MovFile *);
const struct MovPacket *mov_seek(const struct MovFile *, size_t, int64_t);
bool mov_read_indexed(FILE *, struct MovFile *, const struct MovPacket *, MovSink *, void *);
bool vive_mov_requested(int, char **);
int vive_mov_command(int, char **);
#endif
