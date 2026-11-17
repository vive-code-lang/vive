/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mov_index.h"

typedef struct MOVIndexField {
    const char *name;
    size_t rows, count, width;
} MOVIndexField;

#define MOV_INDEX_FIELD(name, field, len) \
    { name, offsetof(MOVStreamContext, field), offsetof(MOVStreamContext, len), \
      sizeof(*((MOVStreamContext *)0)->field) }

enum { MOV_CHUNK_OFFSETS, MOV_PARTIAL_SYNC, MOV_SYNC_SAMPLES };
static const MOVIndexField mov_index_fields[] = {
    [MOV_CHUNK_OFFSETS] = MOV_INDEX_FIELD("STCO", chunk_offsets, chunk_count),
    [MOV_PARTIAL_SYNC] = MOV_INDEX_FIELD("STPS", stps_data, stps_count),
    [MOV_SYNC_SAMPLES] = MOV_INDEX_FIELD("STSS", keyframes, keyframe_count),
};
#undef MOV_INDEX_FIELD

typedef struct MOVIndexRead {
    AVFormatContext *format;
    AVIOContext *io;
    const MOVIndexField *field;
    AVStream *stream;
    uint8_t *private_data;
    void *rows;
} MOVIndexRead;

bool ff_vive_mov_index_read(uint64_t io, uint64_t width, uint64_t *value, uint64_t *ended)
{
    AVIOContext *pb = (AVIOContext *)(uintptr_t)io;
    switch (width) {
    case 1: *value = avio_r8(pb);  break;
    case 3: *value = avio_rb24(pb); break;
    case 4: *value = avio_rb32(pb); break;
    default: *value = avio_rb64(pb); break;
    }
    *ended = pb->eof_reached;
    return true;
}

bool ff_vive_mov_index_describe(uint64_t handle, uint64_t *existing, uint64_t *video, uint64_t *parsing)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    r->stream = r->format->streams[r->format->nb_streams - 1];
    r->private_data = r->stream->priv_data;
    memcpy(&r->rows, r->private_data + r->field->rows, sizeof(r->rows));
    *existing = r->rows != NULL;
    *video = r->stream->codecpar->codec_type == AVMEDIA_TYPE_VIDEO;
    *parsing = ffstream(r->stream)->need_parsing;
    return true;
}

bool ff_vive_mov_index_count(uint64_t handle, uint64_t count)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    unsigned n = count;
    memcpy(r->private_data + r->field->count, &n, sizeof(n));
    return true;
}

bool ff_vive_mov_index_replace(uint64_t handle, uint64_t count, uint64_t *allocated)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    av_free(r->rows);
    ff_vive_mov_index_count(handle, 0);
    r->rows = av_malloc_array(count, r->field->width);
    memcpy(r->private_data + r->field->rows, &r->rows, sizeof(r->rows));
    *allocated = r->rows != NULL;
    return true;
}

bool ff_vive_mov_index_rows(uint64_t handle, uint64_t count, uint64_t width,
                            uint64_t initial, uint64_t *used, uint64_t *ended)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    return vive_mov_index_fill(handle, (uintptr_t)r->io, r->rows, count * r->field->width,
                               count, width, r->field->width, HAVE_BIGENDIAN, initial, used, ended);
}

bool ff_vive_mov_index_absent(uint64_t handle)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    ((MOVStreamContext *)r->stream->priv_data)->keyframe_absent = 1;
    return true;
}

bool ff_vive_mov_index_headers(uint64_t handle)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    ffstream(r->stream)->need_parsing = AVSTREAM_PARSE_HEADERS;
    return true;
}

bool ff_vive_mov_index_log(uint64_t handle, uint64_t event, uint64_t value)
{
    MOVIndexRead *r = (MOVIndexRead *)(uintptr_t)handle;
    const char *name = r->field->name;
    switch (event) {
    case 0: av_log(r->format, AV_LOG_WARNING, "%s outside TRAK\n", name); break;
    case 1: av_log(r->format, AV_LOG_WARNING, "Ignoring duplicated %s atom\n", name); break;
    case 2: av_log(r->format, AV_LOG_WARNING, "Duplicated %s atom\n", name); break;
    case 3: av_log(r->format, AV_LOG_WARNING, "reached eof, corrupted %s atom\n", name); break;
    case 4: av_log(r->format, AV_LOG_WARNING, "Impossible chunk_offset\n"); break;
    case 5: av_log(r->format, AV_LOG_TRACE, "keyframe_count = %u\n", (unsigned)value); break;
    }
    return true;
}

static int read_mov_index(MOVContext *c, AVIOContext *pb, MOVAtom atom, unsigned kind)
{
    MOVIndexRead reader = { .format = c->fc, .io = pb, .field = &mov_index_fields[kind] };
    uint64_t status;
    return vive_mov_index_table((uintptr_t)&reader, (uintptr_t)pb, kind, atom.type, atom.size,
                                c->trak_index >= 0, c->fc->nb_streams, UINT_MAX / sizeof(int),
                                AVERROR_INVALIDDATA, AVERROR(ENOMEM), AVERROR_EOF, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}
