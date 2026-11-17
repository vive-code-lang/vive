/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavformat/internal.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"

static void require(int ok)
{
    if (!ok) exit(2);
}

static AVFormatContext *context(int streams)
{
    AVFormatContext *s = avformat_alloc_context();
    require(s != NULL);
    for (int i = 0; i < streams; ++i) {
        AVStream *st = avformat_new_stream(s, NULL);
        require(st != NULL);
        st->id = 0x100 + i * 7;
    }
    return s;
}

typedef struct {
    enum AVMediaType type;
    enum AVCodecID codec;
    int disposition, discarded, width, height, rate, channels, frames;
    int64_t bitrate;
} Profile;

static void set(AVStream *st, Profile p)
{
    AVCodecParameters *par = st->codecpar;
    par->codec_type = p.type;
    par->codec_id = p.codec;
    par->width = p.width;
    par->height = p.height;
    par->sample_rate = p.rate;
    av_channel_layout_uninit(&par->ch_layout);
    if (p.channels) av_channel_layout_default(&par->ch_layout, p.channels);
    par->bit_rate = p.bitrate;
    st->disposition = p.disposition;
    st->discard = p.discarded ? AVDISCARD_ALL : AVDISCARD_DEFAULT;
    ffstream(st)->codec_info_nb_frames = p.frames;
}

static void best(AVFormatContext *s, enum AVMediaType type, int wanted, int related)
{
    static const AVCodec unwritten = { .name = "<unwritten>" };
    const AVCodec *decoder = &unwritten;
    int no_decoder = av_find_best_stream(s, type, wanted, related, NULL, 0);
    int with_decoder = av_find_best_stream(s, type, wanted, related, &decoder, 0);
    printf("best %d %d %d %d %d %s\n", type, wanted, related, no_decoder, with_decoder,
           decoder ? decoder->name : "<null>");
}

static void rankings(void)
{
    const Profile scores[] = {
        { .type = AVMEDIA_TYPE_UNKNOWN },
        { .type = AVMEDIA_TYPE_DATA, .frames = 1 },
        { .type = AVMEDIA_TYPE_SUBTITLE, .discarded = 1 },
        { .type = AVMEDIA_TYPE_AUDIO }, { .type = AVMEDIA_TYPE_AUDIO, .rate = 48000 },
        { .type = AVMEDIA_TYPE_AUDIO, .rate = 48000, .frames = 1 },
        { .type = AVMEDIA_TYPE_AUDIO, .rate = 48000, .discarded = 1 },
        { .type = AVMEDIA_TYPE_VIDEO }, { .type = AVMEDIA_TYPE_VIDEO, .width = 20 },
        { .type = AVMEDIA_TYPE_VIDEO, .width = 20, .height = 10 },
        { .type = AVMEDIA_TYPE_VIDEO, .disposition = AV_DISPOSITION_ATTACHED_PIC, .width = 20, .height = 10 },
        { .type = AVMEDIA_TYPE_VIDEO, .discarded = 1, .frames = 8 },
    };
    AVFormatContext *empty = context(0);
    printf("empty %d\n", av_find_default_stream_index(empty));
    best(empty, AVMEDIA_TYPE_AUDIO, -1, -1);
    avformat_free_context(empty);
    AVFormatContext *s = context(2);
    for (int i = 0; i < FF_ARRAY_ELEMS(scores); ++i) {
        set(s->streams[0], scores[i]);
        for (int j = 0; j < FF_ARRAY_ELEMS(scores); ++j) {
            set(s->streams[1], scores[j]);
            printf("default %d %d %d\n", i, j, av_find_default_stream_index(s));
        }
    }

    static const struct { int disposition, frames; int64_t bitrate; } rank[] = {
        {0,-1,3}, {0,0,INT64_MIN}, {0,0,-1}, {0,1,0}, {0,4,INT64_MAX}, {0,5,-1},
        {0,5,3}, {0,6,3}, {0,12,2}, {0,INT_MAX,3}, {AV_DISPOSITION_DEFAULT,1,0},
        {AV_DISPOSITION_HEARING_IMPAIRED,12,3}, {AV_DISPOSITION_VISUAL_IMPAIRED,12,3},
        {AV_DISPOSITION_DEFAULT | AV_DISPOSITION_HEARING_IMPAIRED,5,3},
    };
    const Profile audio = { .type = AVMEDIA_TYPE_AUDIO, .codec = AV_CODEC_ID_PCM_S16LE, .rate = 48000, .channels = 2 };
    for (int i = 0; i < FF_ARRAY_ELEMS(rank); ++i) {
        Profile a = audio;
        a.disposition = rank[i].disposition; a.frames = rank[i].frames; a.bitrate = rank[i].bitrate;
        set(s->streams[0], a);
        for (int j = 0; j < FF_ARRAY_ELEMS(rank); ++j) {
            Profile b = audio;
            b.codec = AV_CODEC_ID_PCM_U8;
            b.disposition = rank[j].disposition; b.frames = rank[j].frames; b.bitrate = rank[j].bitrate;
            set(s->streams[1], b);
            printf("rank %d %d\n", i, j);
            best(s, AVMEDIA_TYPE_AUDIO, -1, -1);
        }
    }
    avformat_free_context(s);
}

static int program_pos(const AVFormatContext *s, const AVProgram *p)
{
    for (unsigned i = 0; i < s->nb_programs; ++i)
        if (s->programs[i] == p) return i;
    return -1;
}

static void membership(const AVFormatContext *s)
{
    for (unsigned i = 0; i < s->nb_programs; ++i) {
        const AVProgram *p = s->programs[i];
        printf("program %u id=%d discard=%d pmt=%d wrap=%"PRId64"/%d time=%"PRId64"/%"PRId64" members=",
               i,p->id,p->discard,p->pmt_version,p->pts_wrap_reference,p->pts_wrap_behavior,p->start_time,p->end_time);
        for (unsigned j = 0; j < p->nb_stream_indexes; ++j) printf(" %u", p->stream_index[j]);
        putchar('\n');
    }
}

static void programs(void)
{
    const char *saved[4];
    for (int i = 0; i < 4; ++i) saved[i] = avformat_stream_group_name(i + 1);
    int kinds[] = {INT_MIN, -1, 0, 1, 2, 3, 4, 5, INT_MAX};
    for (int j = 0; j < FF_ARRAY_ELEMS(kinds); ++j) {
        const char *name = avformat_stream_group_name(kinds[j]);
        printf("group %d %s\n", kinds[j], name ? name : "<null>");
    }
    AVFormatContext *s = context(6);
    Profile profiles[] = {
        { .type=AVMEDIA_TYPE_AUDIO,.codec=AV_CODEC_ID_PCM_S16LE,.rate=48000,.channels=2,.frames=5,.bitrate=22 },
        { .type=AVMEDIA_TYPE_VIDEO,.codec=AV_CODEC_ID_H264,.width=32,.height=24,.frames=5 },
        { .type=AVMEDIA_TYPE_AUDIO,.codec=AV_CODEC_ID_NONE,.rate=48000,.channels=2,.disposition=AV_DISPOSITION_DEFAULT },
        { .type=AVMEDIA_TYPE_AUDIO,.codec=AV_CODEC_ID_PCM_U8,.rate=0,.channels=2 },
        { .type=AVMEDIA_TYPE_SUBTITLE,.codec=AV_CODEC_ID_SUBRIP },
        { .type=AVMEDIA_TYPE_AUDIO,.codec=AV_CODEC_ID_AAC,.rate=44100,.channels=0 },
    };
    for (int i = 0; i < 6; ++i) set(s->streams[i], profiles[i]);
    AVProgram *p = av_new_program(s, -8), *q = av_new_program(s, 73), *r = av_new_program(s, 81);
    require(p && q && r);
    av_program_add_stream_index(s,-8,5); av_program_add_stream_index(s,-8,1);
    av_program_add_stream_index(s,73,2); av_program_add_stream_index(s,73,1);
    av_program_add_stream_index(s,73,0); av_program_add_stream_index(s,73,1);
    av_program_add_stream_index(s,81,4);
    av_program_add_stream_index(s,123,0); av_program_add_stream_index(s,73,UINT_MAX);
    membership(s);
    AVProgram outsider = { .id = 73 };
    AVProgram *prev[] = {NULL, p, q, r, &outsider};
    for (int idx = -1; idx <= 6; ++idx)
        for (int j = 0; j < FF_ARRAY_ELEMS(prev); ++j)
            printf("member %d prev=%d pos=%d\n", idx, j,
                   program_pos(s, av_find_program_from_stream(s, prev[j], idx)));

    for (int override = 0; override <= 1; ++override) {
        if (override) {
            s->audio_codec = avcodec_find_decoder(AV_CODEC_ID_FLAC);
            s->video_codec = avcodec_find_decoder(AV_CODEC_ID_MPEG2VIDEO);
            s->subtitle_codec = avcodec_find_decoder(AV_CODEC_ID_DVD_SUBTITLE);
            require(s->audio_codec && s->video_codec && s->subtitle_codec);
        }
        for (int type = AVMEDIA_TYPE_VIDEO; type <= AVMEDIA_TYPE_SUBTITLE; ++type)
            for (int wanted = -1; wanted <= 6; ++wanted)
                for (int related = -1; related <= 6; ++related)
                    best(s, type, wanted, related);
    }
    /* Programs on an existing input can share an ID. New-program lookup and
       stream insertion expose different ordering choices in that case. */
    q->id = p->id;
    printf("duplicate id resolves %d\n", program_pos(s, av_new_program(s, p->id)));
    av_program_add_stream_index(s, p->id, 4);
    membership(s);
    avformat_free_context(s);
    for (int i = 0; i < 4; ++i)
        printf("held name %d %d %s\n", i + 1, saved[i] == avformat_stream_group_name(i + 1),
               saved[i] ? saved[i] : "<null>");
}

static void failures(void)
{
    AVFormatContext *s = context(2);
    av_max_alloc(1);
    AVProgram *p = av_new_program(s, 7);
    av_max_alloc(INT_MAX);
    printf("object refusal %d %u\n", !!p, s->nb_programs);

    /* At a power-of-two boundary the next pointer vector exceeds the size
       of a program, so this refuses publication after object allocation. */
    unsigned count = 1;
    while (count * sizeof(AVProgram *) <= sizeof(AVProgram)) count *= 2;
    for (unsigned i = 0; i < count; ++i) require(av_new_program(s, i) != NULL);
    AVProgram **prior = s->programs;
    av_max_alloc(sizeof(AVProgram));
    p = av_new_program(s, -93);
    av_max_alloc(INT_MAX);
    printf("vector refusal %d %u stable=%d\n", !!p, s->nb_programs, prior == s->programs);
    p = av_new_program(s, -93);
    require(p != NULL);
    printf("retry %d %u\n", program_pos(s, p), s->nb_programs);
    av_program_add_stream_index(s, -93, 0);
    unsigned *members = p->stream_index;
    av_max_alloc(1);
    av_program_add_stream_index(s, -93, 1);
    av_max_alloc(INT_MAX);
    printf("member refusal %u first=%u stable=%d\n", p->nb_stream_indexes, p->stream_index[0], members == p->stream_index);
    av_program_add_stream_index(s, -93, 1);
    av_program_add_stream_index(s, -93, 1);
    printf("member retry %u last=%u\n", p->nb_stream_indexes, p->stream_index[p->nb_stream_indexes-1]);
    avformat_free_context(s);
}

static void frame_bytes(const AVFrame *f, enum AVMediaType type)
{
    if (type == AVMEDIA_TYPE_AUDIO) {
        int planar = av_sample_fmt_is_planar(f->format);
        int channels = f->ch_layout.nb_channels;
        size_t size = (size_t)f->nb_samples * av_get_bytes_per_sample(f->format) * (planar ? 1 : channels);
        printf("decoded audio %d %d %d %d\n", f->format, f->sample_rate,channels,f->nb_samples);
        for (int i = 0; i < (planar ? channels : 1); ++i) fwrite(f->extended_data[i], 1, size, stdout);
    } else {
        int bytes = av_image_get_buffer_size(f->format, f->width, f->height, 1);
        require(bytes > 0);
        uint8_t *buf = av_malloc(bytes);
        require(buf != NULL);
        require(av_image_copy_to_buffer(buf, bytes, (const uint8_t *const *)f->data, f->linesize,
                                        f->format, f->width, f->height, 1) == bytes);
        printf("decoded video %d %d %d\n", f->format, f->width,f->height);
        fwrite(buf, 1, bytes, stdout);
        av_free(buf);
    }
    putchar('\n');
}

static void media(const char *filename, enum AVMediaType type)
{
    AVFormatContext *s = NULL;
    require(avformat_open_input(&s,filename,NULL,NULL) >= 0 && avformat_find_stream_info(s,NULL) >= 0);
    printf("streams %u default=%d\n", s->nb_streams, av_find_default_stream_index(s));
    membership(s);
    const AVCodec *codec;
    int selected = av_find_best_stream(s,type,-1,-1,&codec,0);
    printf("selected %d %s\n", selected, codec ? codec->name : "<null>");
    if (selected >= 0) {
        AVCodecContext *c = avcodec_alloc_context3(codec);
        AVPacket *pkt = av_packet_alloc();
        AVFrame *frame = av_frame_alloc();
        require(c && pkt && frame && avcodec_parameters_to_context(c,s->streams[selected]->codecpar) >= 0);
        require(avcodec_open2(c, codec, NULL) == 0);
        for (;;) {
            int read = av_read_frame(s,pkt);
            if (read >= 0 && pkt->stream_index != selected) { av_packet_unref(pkt); continue; }
            require(avcodec_send_packet(c, read < 0 ? NULL : pkt) >= 0);
            av_packet_unref(pkt);
            int decoded = avcodec_receive_frame(c,frame);
            if (decoded == 0) { frame_bytes(frame,type); break; }
            if (read < 0 || decoded != AVERROR(EAGAIN)) { printf("decode end %d\n", decoded); break; }
        }
        av_frame_free(&frame);
        av_packet_free(&pkt);
        avcodec_free_context(&c);
    }
    avformat_close_input(&s);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 3) {
        media(argv[1], (enum AVMediaType)atoi(argv[2]));
    } else {
        require(argc == 1);
        rankings();
        programs();
        failures();
    }
    return 0;
}
