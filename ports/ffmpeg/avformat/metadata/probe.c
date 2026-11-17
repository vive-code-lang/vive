/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavformat/avformat.h"
#include "libavformat/metadata.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"

static const AVMetadataConv source[] = {
    {"TRACK", "number"}, {"TOTAL", "sum"}, {"track", "shadowed"},
    {"n|ame", "original"}, {"\xc3\x89", "accent"}, {NULL}
};
static const AVMetadataConv dest[] = {
    {"count", "NUMBER"}, {"aggregate", "sum"}, {"unused", "number"},
    {"same", "original"}, {"same", "accent"}, {NULL}
};
static const AVMetadataConv empty[] = {{NULL}};

static void fill(AVDictionary **m, int variant)
{
    const char *keys[] = {"Track", "tRACk", "TOTAL", "sum", "n|ame", "N\\AME", "\xc3\x89", "\xc3\xa9", "free"};
    for (int i = 0; i < 9; i++) {
        int k = (i + variant) % 9;
        av_dict_set(m, keys[k], k % 3 ? "a" : "b", AV_DICT_MULTIKEY);
    }
}

static void show(const AVDictionary *m)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(m, e)))
        printf("[%s=%s]", e->key, e->value);
    putchar('\n');
}

int main(void)
{
    const AVMetadataConv *tables[] = {NULL, source, dest, empty};
    for (unsigned s = 0; s < 4; s++)
        for (unsigned d = 0; d < 4; d++) {
            AVFormatContext *c = avformat_alloc_context();
            if (!c) return 1;
            printf("tables %u %u\n", s, d);
            ff_metadata_conv(NULL, tables[d], tables[s]);
            ff_metadata_conv(&c->metadata, tables[d], tables[s]);
            if (c->metadata) return 2;
            fill(&c->metadata, 0);
            AVDictionary *original = c->metadata;
            for (int i = 0; i < 3; i++) {
                AVStream *st = avformat_new_stream(c, NULL);
                AVProgram *prog = av_new_program(c, i);
                if (!st || !prog) return 3;
                fill(&st->metadata, i+1);
                fill(&prog->metadata, i+3);
            }
            c->chapters = av_calloc(2, sizeof(*c->chapters));
            if (!c->chapters) return 4;
            for (int i = 0; i < 2; i++) {
                c->chapters[i] = av_mallocz(sizeof(*c->chapters[i]));
                if (!c->chapters[i]) return 4;
                c->nb_chapters++;
                fill(&c->chapters[i]->metadata, i+5);
            }
            ff_metadata_conv_ctx(c, tables[d], tables[s]);
            if (d == s && original != c->metadata) return 5;
            show(c->metadata);
            for (unsigned i = 0; i < c->nb_streams; i++) show(c->streams[i]->metadata);
            for (unsigned i = 0; i < c->nb_chapters; i++) show(c->chapters[i]->metadata);
            for (unsigned i = 0; i < c->nb_programs; i++) show(c->programs[i]->metadata);
            avformat_free_context(c);
        }
    return ferror(stdout);
}
