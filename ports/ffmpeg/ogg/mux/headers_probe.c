/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavformat/oggenc.c"

static void bytes(const uint8_t *p, int n)
{
    if (!p) {
        putchar('-');
        return;
    }
    for (int i = 0; i < n; i++)
        printf("%02x", p[i]);
}

static int check(int kind, int size, int exact, int tags, int preferred, int limit, int public)
{
    AVFormatContext *s = avformat_alloc_context();
    if (!s) return 1;
    if (public) {
        avformat_free_context(s);
        if (avformat_alloc_output_context2(&s, NULL, "ogg", NULL) < 0 ||
            avio_open_dyn_buf(&s->pb) < 0) return 2;
        s->flags |= AVFMT_FLAG_BITEXACT;
    }
    AVStream *st = avformat_new_stream(s, NULL);
    if (!st) return 3;
    AVCodecParameters *par = st->codecpar;
    const enum AVCodecID ids[] = {AV_CODEC_ID_FLAC, AV_CODEC_ID_SPEEX, AV_CODEC_ID_OPUS, AV_CODEC_ID_VP8};
    par->codec_id = ids[kind];
    par->codec_type = kind == 3 ? AVMEDIA_TYPE_VIDEO : AVMEDIA_TYPE_AUDIO;
    par->width = 341;
    par->height = 201;
    par->sample_aspect_ratio = (AVRational){22, 19};
    par->sample_rate = 48000;
    av_channel_layout_default(&par->ch_layout, 2);
    if (size) {
        par->extradata = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!par->extradata) return 4;
        for (int i = 0; i < size; ++i)
            par->extradata[i] = i * 17 + 1;
        par->extradata_size = size;
    }
    st->time_base = (AVRational){1, 90000};
    st->r_frame_rate = preferred ? (AVRational){30000, 1001} : (AVRational){0, 1};
    if (tags) {
        av_dict_set(&st->metadata, "album_artist", "Mañana", 0);
        av_dict_set(&st->metadata, "title", "♫", 0);
    }
    AVChapter chapter = { .start = 1234, .time_base = {1, 1000} }, *chapters[] = {&chapter};
    av_dict_set(&chapter.metadata, "title", "Part one", 0);
    int ret;
    OGGStreamContext os = { 0 };
    if (limit)
        av_max_alloc(limit);
    if (public) {
        ret = avformat_write_header(s, NULL);
    }
#ifdef VIVE_FFMPEG_OGG_MUX_HEADERS_H
    else {
        ret = oh_build((ViveOggHeader){ .out = &os, .par = par, .metadata = &st->metadata,
            .bitexact = exact, .chapters = kind == 2 ? chapters : NULL,
            .nb_chapters = kind == 2, .format = s, .stream = st }, kind);
    }
#else
    else if (kind == 0) {
        ret = ogg_build_flac_headers(par, &os, exact, &st->metadata);
    } else if (kind == 1) {
        ret = ogg_build_speex_headers(par, &os, exact, &st->metadata);
    } else if (kind == 2) {
        ret = ogg_build_opus_headers(par, &os, exact, &st->metadata, chapters, 1);
    } else {
        ret = ogg_build_vp8_headers(s, st, &os, exact);
    }
#endif
    av_max_alloc(SIZE_MAX);
    printf("%s %d %d %d %d %d %d : %d %d/%d ", public ? "mux" : "builder", kind, size,
           exact, tags, preferred, limit, ret, st->time_base.num, st->time_base.den);
    if (public) {
        if (ret == 0 && av_write_trailer(s) < 0) return 5;
        uint8_t *p;
        int n = avio_close_dyn_buf(s->pb, &p);
        s->pb = NULL;
        if (n < 0) return 6;
        bytes(p, n);
        av_free(p);
    } else {
        printf("%d %d %d ", os.isvp8, os.header_len[0], os.header_len[1]);
        bytes(os.header[0], os.header_len[0]);
        putchar(' ');
        bytes(os.header[1], os.header_len[1]);
        av_free(os.header[0]);
        av_free(os.header[1]);
    }
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(st->metadata, e)))
        printf(" %s=%s", e->key, e->value);
    putchar('\n');
    av_dict_free(&chapter.metadata);
    avformat_free_context(s);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    const int minimums[] = {34, 80, 19, 0};
    for (int k = 0; k < 4; ++k) {
        int n = minimums[k];
        for (int exact = 0; exact <= 1; ++exact)
            for (int tags = 0; tags <= 1; ++tags)
                for (int preferred = 0; preferred <= (k == 3); ++preferred)
                    if (check(k, n + 8, exact, tags, preferred, 0, 0)) return 7;
        if ((n && check(k, n - 1, 1, 1, 1, 0, 0)) ||
            check(k, n, 1, 1, 1, 1, 0) || check(k, n, 1, 1, 1, 256, 0) ||
            check(k, n, 1, 1, 1, 0, 1)) return 7;
    }
    const int offsets[] = {0, 4, 7, 8, INT_MAX};
    for (int i = 0; i < 5; ++i)
        for (int framing = 0; framing < 2; ++framing) {
            AVDictionary *dict = NULL;
            av_dict_set(&dict, "album_artist", "artist", 0);
            int size = -1;
            uint8_t *p = ogg_write_vorbiscomment(offsets[i], 1, &size, &dict, framing, NULL, 0);
            printf("envelope %d %d : %d ", offsets[i], framing, size);
            bytes(p, size);
            putchar('\n');
            av_free(p);
            av_dict_free(&dict);
        }
    return ferror(stdout);
}
