/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_compression.h"

typedef struct MkvDecompression {
    MatroskaTrackEncoding *coding;
    const uint8_t *input;
    int input_size;
    uint8_t *output;
    union {
        unsigned char unused;
#if CONFIG_ZLIB
        z_stream z;
#endif
#if CONFIG_BZLIB
        bz_stream bz;
#endif
    } stream;
} MkvDecompression;

static MkvDecompression *mkv_comp(uint64_t host)
{
    return (MkvDecompression *)(uintptr_t)host;
}

bool ff_vive_mkv_comp_header(uint64_t host, uint64_t *size, uint64_t *present)
{
    EbmlBin *settings = &mkv_comp(host)->coding->compression.settings;
    *size = settings->size;
    *present = !!settings->data;
    return true;
}

bool ff_vive_mkv_comp_log(uint64_t host)
{
    av_log(NULL, AV_LOG_ERROR, "Compression size but no data in headerstrip\n");
    return true;
}

bool ff_vive_mkv_comp_allocate(uint64_t host, uint64_t capacity, uint64_t *allocated)
{
    MkvDecompression *state = mkv_comp(host);
    state->output = av_malloc(capacity);
    *allocated = state->output != NULL;
    return true;
}

bool ff_vive_mkv_comp_grow(uint64_t host, uint64_t capacity, uint64_t *allocated)
{
    MkvDecompression *state = mkv_comp(host);
    uint8_t *newbuf = av_realloc(state->output, capacity);
    *allocated = !!newbuf;
    if (newbuf) state->output = newbuf;
    return true;
}

bool ff_vive_mkv_comp_release(uint64_t host)
{
    av_free(mkv_comp(host)->output);
    return true;
}

bool ff_vive_mkv_comp_prefix(uint64_t host, uint64_t length)
{
    MkvDecompression *state = mkv_comp(host);
    EbmlBin *prefix = &state->coding->compression.settings;
    return vive_mkv_compression_join(state->input, state->input_size, prefix->data, prefix->size,
                                     state->output, length);
}

bool ff_vive_mkv_comp_init(uint64_t host, uint64_t mode, uint64_t *ready)
{
    MkvDecompression *state = mkv_comp(host);
#if CONFIG_ZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_ZLIB) {
        z_stream *z = &state->stream.z;
        *z = (z_stream){0};
        *ready = inflateInit(z) == Z_OK;
        z->next_in = (uint8_t *)state->input;
        z->avail_in = state->input_size;
        return true;
    }
#endif
#if CONFIG_BZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_BZLIB) {
        bz_stream *bz = &state->stream.bz;
        *bz = (bz_stream){0};
        *ready = BZ2_bzDecompressInit(bz, 0, 0) == BZ_OK;
        bz->next_in = (char *)state->input;
        bz->avail_in = state->input_size;
        return true;
    }
#endif
    return false;
}

bool ff_vive_mkv_comp_step(uint64_t host, uint64_t mode, uint64_t capacity, uint64_t *again,
                           uint64_t *complete, uint64_t *no_memory, uint64_t *written)
{
    MkvDecompression *state = mkv_comp(host);
#if CONFIG_ZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_ZLIB) {
        z_stream *z = &state->stream.z;
        z->avail_out = capacity - z->total_out;
        z->next_out = state->output + z->total_out;
        int res = inflate(z, Z_NO_FLUSH);
        *again = res == Z_OK;
        *complete = res == Z_STREAM_END;
        *no_memory = res == Z_MEM_ERROR;
        *written = z->total_out;
        return true;
    }
#endif
#if CONFIG_BZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_BZLIB) {
        bz_stream *bz = &state->stream.bz;
        bz->avail_out = capacity - bz->total_out_lo32;
        bz->next_out = (char *)state->output + bz->total_out_lo32;
        int res = BZ2_bzDecompress(bz);
        *again = res == BZ_OK;
        *complete = res == BZ_STREAM_END;
        *no_memory = res == BZ_MEM_ERROR;
        *written = bz->total_out_lo32;
        return true;
    }
#endif
    int input = state->input_size, remaining = capacity;
    int res = av_lzo1x_decode(state->output, &remaining, state->input, &input);
    *again = res == AV_LZO_OUTPUT_FULL;
    *complete = res == 0;
    *no_memory = 0;
    *written = capacity - remaining;
    return true;
}

bool ff_vive_mkv_comp_end(uint64_t host, uint64_t mode)
{
    MkvDecompression *state = mkv_comp(host);
#if CONFIG_ZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_ZLIB) inflateEnd(&state->stream.z);
#endif
#if CONFIG_BZLIB
    if (mode == MATROSKA_TRACK_ENCODING_COMP_BZLIB) BZ2_bzDecompressEnd(&state->stream.bz);
#endif
    return true;
}

bool ff_vive_mkv_comp_publish(uint64_t host, uint64_t size, uint64_t padding)
{
    return vive_mkv_compression_zero(mkv_comp(host)->output + size, padding);
}
