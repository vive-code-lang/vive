/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Record each parser-issued AVIO operation with its resulting cursor and CRC
 * state. Calls made inside FFmpeg's AVIO implementation keep their real ABI. */
static void tag_trace_io(AVIOContext *io, const char *op, int64_t arg, int64_t result)
{
    printf("op %s %"PRId64" %"PRId64" at %"PRId64" crc %lu active %d\n", op, arg, result,
           avio_tell(io), io->checksum, !!io->update_checksum);
}

#define TAG_TRACE_READ(name, type)                                 \
    static type tag_trace_##name(AVIOContext *io)                  \
    {                                                              \
        type value = name(io);                                     \
        tag_trace_io(io, #name, 0, value);                         \
        return value;                                              \
    }
TAG_TRACE_READ(avio_r8, int)
TAG_TRACE_READ(avio_rb16, unsigned)
TAG_TRACE_READ(avio_rb24, unsigned)
TAG_TRACE_READ(avio_rb32, unsigned)
TAG_TRACE_READ(avio_size, int64_t)
TAG_TRACE_READ(avio_tell, int64_t)
TAG_TRACE_READ(ffio_get_checksum, unsigned long)
#undef TAG_TRACE_READ

static int tag_trace_read(AVIOContext *io, uint8_t *dst, int count)
{
    int rc = avio_read(io, dst, count);
    tag_trace_io(io, "avio_read", count, rc);
    return rc;
}

static int64_t tag_trace_skip(AVIOContext *io, int64_t offset)
{
    int64_t result = avio_skip(io, offset);
    tag_trace_io(io, "avio_skip", offset, result);
    return result;
}

static int64_t tag_trace_seek(AVIOContext *io, int64_t pos, int whence)
{
    int64_t result = avio_seek(io, pos, whence);
    tag_trace_io(io, "avio_seek", pos, result);
    return result;
}

static void tag_trace_init(AVIOContext *io, unsigned long (*update)(unsigned long, const uint8_t *, unsigned),
                           unsigned long initial)
{
    ffio_init_checksum(io, update, initial);
    tag_trace_io(io, "ffio_init_checksum", initial, 0);
}

#define avio_r8 tag_trace_avio_r8
#define avio_rb16 tag_trace_avio_rb16
#define avio_rb24 tag_trace_avio_rb24
#define avio_rb32 tag_trace_avio_rb32
#define avio_size tag_trace_avio_size
#define avio_tell tag_trace_avio_tell
#define avio_read tag_trace_read
#define avio_skip tag_trace_skip
#define avio_seek tag_trace_seek
#define ffio_init_checksum tag_trace_init
#define ffio_get_checksum tag_trace_ffio_get_checksum
