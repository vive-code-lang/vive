/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavformat/avio_internal.h"
#include "libavformat/vorbiscomment.h"
#include "libavutil/dict.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

/* Give strlen a real, readable string at the 32-bit wire boundary while
 * backing all of its repeated pages with the same small file. */
static char *large_string(size_t n)
{
    const size_t chunk = 32u << 20;
    size_t size = (n / chunk + 1) * chunk;
    char *p = mmap(NULL, size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    FILE *file = tmpfile();
    if (p == MAP_FAILED || !file || ftruncate(fileno(file), chunk))
        exit(6);
    char *data = mmap(NULL, chunk, PROT_READ | PROT_WRITE, MAP_SHARED, fileno(file), 0);
    if (data == MAP_FAILED)
        exit(6);
    memset(data, 'x', chunk);
    munmap(data, chunk);
    for (size_t at = 0; at < size; at += chunk)
        if (mmap(p + at, chunk, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED,
                 fileno(file), 0) == MAP_FAILED)
            exit(6);
    fclose(file);
    p[n] = 0;
    return p;
}

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    int mode = atoi(argv[1]), n = atoi(argv[2]);
    const char *vendor = mode & 2 ? "" : "Vivé";
    AVDictionary *dict = NULL;
    if (mode & 1) {
        av_dict_set(&dict, "title", "Ω=global", 0);
        av_dict_set(&dict, "ARTIST", "first", 0);
        av_dict_set(&dict, "ARTIST", "second", AV_DICT_MULTIKEY);
        av_dict_set(&dict, "empty", "", 0);
    }
    AVChapter **chapters = av_calloc(n, sizeof(*chapters));
    const int64_t starts[] = { 0, 1234, -999, -36001234, 90061001, INT64_C(2147483648250),
                               500, -500, INT64_C(1) << 53 };
    const AVRational rates[] = {{ 1,1000 }, { 1,90000 }, { 1001,12000 }, { 1,1 }};
    for (int i = 0; i < n; ++i) {
        AVChapter *c = chapters[i] = av_mallocz(sizeof(*c));
        if (!c)
            return 3;
        c->start = starts[i % 9];
        c->time_base = rates[(i / 9) % 4];
        if (i % 31 == 0 || i == 999 || i == 1000) {
            av_dict_set(&c->metadata, "title", "épisode", 0);
            av_dict_set(&c->metadata, "TITLE", "untouched", AV_DICT_MATCH_CASE);
            av_dict_set(&c->metadata, "titleX", "exact only", 0);
        }
    }
    AVDictionaryEntry *entry = NULL, *second = NULL;
    char *original = NULL, *other = NULL, *large = NULL;
    size_t bytes_mapped = 0;
    if (mode & (8 | 16)) {
        size_t len = mode & 16 ? (1u << 30) : UINT32_MAX - (n ? 13u : 0u);
        large = large_string(len);
        bytes_mapped = ((len >> 25) + 1) << 25;
        entry = av_dict_get(n ? chapters[0]->metadata : dict, "title", NULL, 0);
        original = entry->value;
        entry->value = large;
        if (mode & 16) {
            second = av_dict_get(dict, "ARTIST", NULL, 0);
            other = second->value;
            second->value = large;
        }
    }
    if (mode & 4) {
        av_max_alloc(1);
        int size = ff_vorbiscomment_length(dict, vendor, chapters, n);
        av_max_alloc(SIZE_MAX);
        printf("allocation %d\n", size);
    }
    int size = ff_vorbiscomment_length(dict, vendor, chapters, n);
    AVIOContext *io = NULL;
    if ((mode & 16 ? ffio_open_null_buf(&io) : avio_open_dyn_buf(&io)) < 0)
        return 4;
    int written = ff_vorbiscomment_write(io, dict, vendor, chapters, n);
    uint8_t *buf = NULL;
    int bytes = mode & 16 ? ffio_close_null_buf(io) : avio_close_dyn_buf(io, &buf);
    printf("%d %d %d\n", size, written, bytes);
    FILE *out = fopen(argv[3], "wb");
    if (!out || (!(mode & 16) && (bytes < 0 || fwrite(buf, 1, bytes, out) != (size_t)bytes)) || fclose(out))
        return 5;
    av_free(buf);
    if (large) {
        entry->value = original;
        if (second)
            second->value = other;
        munmap(large, bytes_mapped);
    }
    for (int i = 0; i < n; ++i) {
        av_dict_free(&chapters[i]->metadata);
        av_free(chapters[i]);
    }
    av_free(chapters);
    av_dict_free(&dict);
    return 0;
}
