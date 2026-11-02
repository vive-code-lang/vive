/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare the installed public matcher and the normal FFTools object on the
 * same AVFormatContext. No private FFmpeg layout is manufactured. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fftools/cmdutils.h"
#include "libavcodec/codec_id.h"
#include "libavutil/mem.h"

const char program_name[] = "specifier-client";
const int program_birth_year = 2026;
void show_help_default(const char *opt, const char *arg) { abort(); }

static AVFormatContext *context(void)
{
    enum AVMediaType types[] = { AVMEDIA_TYPE_AUDIO, AVMEDIA_TYPE_VIDEO,
        AVMEDIA_TYPE_AUDIO, AVMEDIA_TYPE_VIDEO, AVMEDIA_TYPE_SUBTITLE,
        AVMEDIA_TYPE_DATA, AVMEDIA_TYPE_ATTACHMENT, AVMEDIA_TYPE_UNKNOWN,
        AVMEDIA_TYPE_AUDIO, AVMEDIA_TYPE_AUDIO, AVMEDIA_TYPE_VIDEO };
    AVFormatContext *s = avformat_alloc_context();
    enum AVCodecID ids[] = { AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_FFV1,
        AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_MJPEG, AV_CODEC_ID_SUBRIP,
        AV_CODEC_ID_BIN_DATA, AV_CODEC_ID_TTF, AV_CODEC_ID_NONE,
        AV_CODEC_ID_NONE, AV_CODEC_ID_PCM_S16LE, AV_CODEC_ID_FFV1 };
    int members[][5] = {{3,2,6,0,4}, {9,0,1,8,2}, {8,3,2,0,10}};
    for (int i = 0; i < 11; i++) {
        AVStream *st = avformat_new_stream(s, NULL);
        AVCodecParameters *p = st->codecpar;
        st->id = i == 2 ? -9 : 256 + i;
        p->codec_type = types[i]; p->codec_id = ids[i];
        if (types[i] == AVMEDIA_TYPE_VIDEO) {
            p->width = 16; p->height = i == 10 ? 0 : 16;
            p->format = AV_PIX_FMT_YUV420P;
        } else if (types[i] == AVMEDIA_TYPE_AUDIO) {
            p->sample_rate = i == 9 ? 0 : 48000;
            p->format = AV_SAMPLE_FMT_S16;
            av_channel_layout_default(&p->ch_layout, 2);
        }
        if (i == 3) st->disposition = AV_DISPOSITION_ATTACHED_PIC;
        if (i == 0 || i == 2) st->disposition |= AV_DISPOSITION_DEFAULT;
        if (i == 2) st->disposition |= AV_DISPOSITION_FORCED | AV_DISPOSITION_COMMENT;
        if (i % 2 == 0) av_dict_set(&st->metadata, "language", i == 4 ? "eng:US" : "eng", 0);
        if (i == 1 || i == 2) av_dict_set(&st->metadata, "a:b", "x:y", 0);
        if (i == 3) av_dict_set(&st->metadata, "with space", " a'b ", 0);
    }
    for (int i = 0; i < 3; i++) {
        int id = (int[]){101,102,-7}[i];
        av_new_program(s, id);
        for (int j = 0; j < 5; j++) av_program_add_stream_index(s, id, members[i][j]);
    }
    for (int i = 0; i < 3; i++) {
        AVStreamGroup *g = avformat_stream_group_create(s, AV_STREAM_GROUP_PARAMS_TILE_GRID, NULL);
        g->id = (int[]){17,41,0}[i];
        for (int j = 4; j >= 0; j--)
            if (avformat_stream_group_add_stream(g, s->streams[members[i][j]]) < 0) abort();
    }
    return s;
}

static void field(const char *p)
{
    if (!p) { printf(" -"); return; }
    printf(" +");
    for (; *p; p++) printf("%02x", (unsigned char)*p);
}

static void examine(AVFormatContext *s, const char *spec, size_t memory)
{
    for (int rem = 0; rem < 2; rem++) {
        StreamSpecifier ss;
        av_max_alloc(memory);
        errno = 0;
        int ret = stream_specifier_parse(&ss, spec, rem, NULL), err = errno;
        av_max_alloc(INT_MAX);
        printf(" T%d,%d,%d,%d,%d,%"PRId64",%d,%d,%d,%d",
               rem, ret, err, ss.idx, ss.stream_list, ss.list_id, ss.media_type,
               ss.no_apic, ss.usable_only, ss.disposition);
        field(ss.meta_key); field(ss.meta_val); field(ss.remainder);
        if (ret == 0) {
            printf(" ");
            for (unsigned i = 0; i < s->nb_streams; i++)
                printf("%u", stream_specifier_match(&ss, s, s->streams[i], NULL));
        }
        stream_specifier_uninit(&ss);
    }
    printf(" P");
    for (unsigned i = 0; i < s->nb_streams; i++) {
        av_max_alloc(memory);
        errno = 0;
        int ret = avformat_match_stream_specifier(s, s->streams[i], spec);
        int err = errno;
        av_max_alloc(INT_MAX);
        printf(" %d,%d", ret, err);
    }
    puts("");
}

static uint64_t tick(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return UINT64_C(1000000000) * ts.tv_sec + ts.tv_nsec;
}

static void clock_selectors(AVFormatContext *s, const char *spec, int rounds)
{
    StreamSpecifier ss;
    uint64_t sum = 0, start = tick();
    for (int r = 0; r < rounds; r++)
        for (unsigned i = 0; i < s->nb_streams; i++)
            sum += avformat_match_stream_specifier(s, s->streams[i], spec);
    uint64_t pub = tick() - start;
    start = tick();
    for (int r = 0; r < rounds; r++) {
        if (stream_specifier_parse(&ss, spec, 0, NULL) < 0) abort();
        for (unsigned i = 0; i < s->nb_streams; i++)
            sum += stream_specifier_match(&ss, s, s->streams[i], NULL);
        stream_specifier_uninit(&ss);
    }
    printf("%"PRIu64" %"PRIu64" %"PRIu64"\n", sum, pub, tick()-start);
}

int main(int argc, char **argv)
{
    AVFormatContext *s = context();
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 4 && !strcmp(argv[1], "clock"))
        clock_selectors(s, argv[2], atoi(argv[3]));
    else {
        char spec[4096];
        size_t memory = argc == 2 ? strtoul(argv[1], NULL, 10) : INT_MAX;
        while (fgets(spec, sizeof(spec), stdin)) {
            spec[strcspn(spec, "\n")] = 0;
            examine(s, spec, memory);
        }
    }
    avformat_free_context(s);
    return 0;
}
