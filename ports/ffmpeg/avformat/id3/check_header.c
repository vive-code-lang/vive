/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "libavformat/avformat.h"
#include "libavformat/id3v2.h"
#include "libavformat/id3v1.h"
#include "libavutil/mem.h"
#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

typedef struct Input {
    uint8_t bytes[384];
    int size, pos, reads, seeks, settings;
} Input;

static void word(int64_t n) { fwrite(&n, sizeof(n), 1, stdout); }

static int read_bytes(void *opaque, uint8_t *dest, int size)
{
    Input *in = opaque;
    int n = FFMIN(size, in->size - in->pos);
    if (!n) n = AVERROR_EOF;
    if ((in->settings & 8) && in->reads == 1) n = AVERROR(EIO);
    if (n > 0) {
        memcpy(dest, in->bytes + in->pos, n);
        in->pos += n;
    }
    ++in->reads;
    word(1); word(size); word(n);
    return n;
}

static int64_t seek_to(void *opaque, int64_t offset, int whence)
{
    Input *in = opaque;
    int64_t n = offset;
    if (whence == AVSEEK_SIZE) n = (in->settings & 4) ? AVERROR(ENOSYS) : in->size;
    else {
        if (whence == SEEK_CUR) n += in->pos;
        if (whence == SEEK_END) n += in->size;
        if (n < 0 || n > in->size || (in->settings & 16)) n = AVERROR(EINVAL);
        else in->pos = n;
    }
    ++in->seeks;
    word(2); word(whence); word(offset); word(n);
    return n;
}

static unsigned trailer(unsigned seed, int size, int settings, int deny)
{
    static const unsigned char fields[] = { 32, 'A', 0xe9, 32, 'T', 'Z', 32, 32, 0 };
    Input in = { .size = size, .settings = settings };
    AVFormatContext *ctx = avformat_alloc_context();
    uint8_t *buffer = av_malloc(31);
    AVIOContext *pb = avio_alloc_context(buffer, 31, 0, &in, read_bytes, NULL, seek_to);
    if (!ctx || !pb) return 0;
    ctx->pb = pb;
    pb->seekable = (settings & 1) ? AVIO_SEEKABLE_NORMAL : 0;
    pb->direct = !!(settings & 2);
    if (size >= 128) {
        uint8_t *tag = in.bytes + size - 128;
        memcpy(tag, seed % 13 ? "TAG" : "TA?", 3);
        for (int i = 3; i < 127; ++i) {
            tag[i] = seed & 2 ? fields[(i + seed) % sizeof(fields)] : (seed & 4 ? ' ' : 'q');
        }
        if (seed & 1) { tag[125] = 0; tag[126] = seed; }
        tag[127] = seed;
    }
    av_dict_set(&ctx->metadata, "title", "existing", 0);
    avio_seek(pb, seed % (size + 1), SEEK_SET);
    av_max_alloc(deny ? 1 : INT_MAX);
    ff_id3v1_read(ctx);
    av_max_alloc(INT_MAX);
    word(3); word(avio_tell(pb)); word(av_dict_count(ctx->metadata));
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(ctx->metadata, e))) {
        fwrite(e->key, 1, strlen(e->key) + 1, stdout);
        fwrite(e->value, 1, strlen(e->value) + 1, stdout);
    }
    unsigned calls = in.reads + in.seeks;
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    ctx->pb = NULL;
    avformat_free_context(ctx);
    return calls;
}

int main(void)
{
    uint32_t random = 1;
    int sizes[] = {0, 127, 128, 129, 317};
    unsigned cases = 0, io = 0;
    for (unsigned i = 0; i < 65536; ++i) {
        char magic[3] = {'I', 'D', (char)(i >> 8)};
        uint8_t src[10];
        for (int j = 0; j < 10; ++j) {
            random = random * 1664525u + 1013904223u;
            src[j] = random >> 24;
        }
        if (i & 1) memcpy(src, magic, 3);
        if (i & 2) for (int j = 6; j < 10; ++j) src[j] &= 127;
        if (i & 4) src[3] = 255;
        if (i & 8) src[4] = 255;
        word(ff_id3v2_match(src, magic)); word(ff_id3v2_tag_len(src));
    }
    for (unsigned i = 0; i < 256; ++i) {
        io += trailer(i, 317, 1 | ((i & 1) << 1), 0);
        ++cases;
    }
    for (unsigned i = 0; i < sizeof(sizes)/sizeof(*sizes); ++i)
    for (int flags = 0; flags < 32; ++flags)
    for (int deny = 0; deny < 2; ++deny) {
        io += trailer(29 + i, sizes[i], flags, deny);
        ++cases;
    }
    fprintf(stderr, "65536 header controls, %u trailer sessions, %u AVIO reads/seeks\n", cases, io);
    return 0;
}
