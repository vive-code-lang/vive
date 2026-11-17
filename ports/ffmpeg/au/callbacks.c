/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Call the registered demux/mux directly so AVIO cursor positions and allocation
 * failures remain observable before libavformat's public open path tears them down. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavformat/mux.h"
#include "libavutil/common.h"
#include "libavutil/dict.h"
#include "libavutil/error.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

extern const FFInputFormat ff_au_demuxer;
extern const FFOutputFormat ff_au_muxer;

typedef struct Input {
    const uint8_t *bytes;
    int size, at, chunk;
} Input;

static int read_input(void *opaque, uint8_t *dst, int size)
{
    Input *in = opaque;
    size = FFMIN(size, FFMIN(in->chunk, in->size - in->at));
    if (!size)
        return AVERROR_EOF;
    memcpy(dst, in->bytes + in->at, size);
    in->at += size;
    return size;
}

static void read_case(const uint8_t *bytes, int size, int chunk, size_t limit)
{
    Input in = { bytes, size, 0, chunk };
    AVFormatContext *f = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(31), 31, 0, &in, read_input, NULL, NULL);
    const AVDictionaryEntry *entry = NULL;
    f->pb = io;
    av_max_alloc(limit);
    int result = ff_au_demuxer.read_header(f);
    av_max_alloc(SIZE_MAX);
    printf("read %d %d %zu %d %"PRId64" %d %u", size, chunk, limit, result, avio_tell(io), io->error,
           f->nb_streams);
    while ((entry = av_dict_iterate(f->metadata, entry)))
        printf(" %s=%s", entry->key, entry->value);
    puts("");
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_free_context(f);
}

static void write_case(int large, size_t limit, int supported)
{
    AVFormatContext *f = NULL;
    uint8_t *wire = NULL;
    char text[5001];
    memset(text, 'v', sizeof(text) - 1);
    text[large ? sizeof(text) - 1 : 1] = 0;
    if (avformat_alloc_output_context2(&f, NULL, "au", NULL) < 0)
        exit(2);
    AVStream *st = avformat_new_stream(f, NULL);
    st->codecpar->codec_id = supported ? AV_CODEC_ID_PCM_S16BE : AV_CODEC_ID_FLAC;
    st->codecpar->sample_rate = 8000;
    st->codecpar->ch_layout.nb_channels = 1;
    av_dict_set(&f->metadata, "title", text, 0);
    av_dict_set(&f->metadata, "Genre", "x", 0);
    if (avio_open_dyn_buf(&f->pb) < 0)
        exit(2);
    av_max_alloc(limit);
    int result = ff_au_muxer.write_header(f);
    av_max_alloc(SIZE_MAX);
    int size = avio_close_dyn_buf(f->pb, &wire);
    printf("write %d %zu %d %d %d %u\n", large, limit, supported, result, size, st->codecpar->codec_tag);
    fwrite(wire, 1, size, stdout);
    av_free(wire);
    avformat_free_context(f);
}

int main(void)
{
    uint8_t bytes[6000] = {0};
    AV_WB32(bytes, 0x2e736e64); AV_WB32(bytes+4, 24); AV_WB32(bytes+8, 256);
    AV_WB32(bytes+12, 3); AV_WB32(bytes+16, 8000); AV_WB32(bytes+20, 1);
    av_log_set_level(AV_LOG_QUIET);
    for (int i = 0; i <= 24; ++i) {
        AVProbeData probe = { .buf = bytes, .buf_size = i };
        printf("probe %d %d\n", i, ff_au_demuxer.read_probe(&probe));
        read_case(bytes, i, 3, SIZE_MAX);
    }
    for (int field = 0; field < 6; ++field) {
        uint32_t saved = AV_RB32(bytes + 4*field);
        AV_WB32(bytes + 4*field, 0);
        AVProbeData probe = { .buf = bytes, .buf_size = sizeof(bytes) };
        printf("zero %d %d\n", field, ff_au_demuxer.read_probe(&probe));
        read_case(bytes, 32, 1, SIZE_MAX);
        AV_WB32(bytes + 4*field, saved);
    }
    AV_WB32(bytes+8, 0x80000001);
    read_case(bytes, 32, 4, SIZE_MAX);
    AV_WB32(bytes+8, UINT32_MAX);
    AV_WB32(bytes+4, sizeof(bytes));
    /* Exercise key finalization, value finalization, growth and partial dictionary
     * ownership at the same limit. The reader can deliver tiny AVIO chunks. */
    memcpy(bytes + 24, "Track=2\nArtist=", 15);
    memset(bytes + 39, 'A', 2990);
    memcpy(bytes + 3029, "\n", 1);
    memset(bytes + 3030, 'X', 2300);
    memcpy(bytes + 5330, "=unknown\nTitle=Done", 19);
    const size_t limits[] = {0, 1, 5, 8, 16, 32, 64, 128, 1024, 2400, 3200, 4096, 8192, SIZE_MAX};
    for (size_t i = 0; i < sizeof(limits) / sizeof(*limits); ++i) {
        read_case(bytes, sizeof(bytes), 13, limits[i]);
        for (int large = 0; large < 2; ++large)
            write_case(large, limits[i], 1);
    }
    for (int n = 23; n <= 26; ++n)
        read_case(bytes, n, 1, SIZE_MAX);
    read_case(bytes, sizeof(bytes) - 1, 31, SIZE_MAX);
    write_case(0, SIZE_MAX, 0);
    return 0;
}
