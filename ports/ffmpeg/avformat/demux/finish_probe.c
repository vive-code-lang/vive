/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile the upstream callbacks and the original finish/cleanup statements in this unit. */
#include "libavformat/demux.c"
#include "finish_abi.h"

enum Failure { OK, TO, CHAPTERS, FROM, CPB_ALLOC, CPB_ADD, CLOSE };
static enum Failure failure;
static void *pending_cpb;
static int calls_to, calls_from, calls_close;

static int trace_to(AVCodecContext *avctx, const AVCodecParameters *par)
{
    printf("copy to %d\n", calls_to);
    if (++calls_to == 2 && failure == TO)
        return AVERROR(EFAULT);
    return avcodec_parameters_to_context(avctx, par);
}

static int trace_from(AVFormatContext *ic, AVCodecParameters *par, const AVCodecContext *avctx)
{
    printf("copy from %d\n", calls_from);
    if (++calls_from == 2 && failure == FROM)
        return AVERROR(ENOSPC);
    return parameters_from_context(ic, par, avctx);
}

static int trace_chapters(AVFormatContext *ic)
{
    puts("chapters");
    return failure == CHAPTERS ? AVERROR(ENOMEM) : compute_chapters_end(ic);
}

static AVCPBProperties *trace_cpb(size_t *size)
{
    puts("cpb alloc");
    if (failure == CPB_ALLOC)
        return NULL;
    return pending_cpb = av_cpb_properties_alloc(size);
}

static AVPacketSideData *trace_add(AVPacketSideData **sd, int *count,
                                   enum AVPacketSideDataType type, void *data, size_t size, int flags)
{
    const AVCPBProperties *p = data;
    printf("cpb add %"PRId64" %"PRId64" %"PRId64"\n", p->buffer_size, p->min_bitrate, p->max_bitrate);
    if (failure == CPB_ADD)
        return NULL;
    pending_cpb = NULL;
    return av_packet_side_data_add(sd, count, type, data, size, flags);
}

static void trace_free(void *p)
{
    if (p == pending_cpb && p) {
        puts("cpb free");
        pending_cpb = NULL;
    }
    av_free(p);
}

static int trace_close(FFStream *st)
{
    printf("close %d\n", st->pub.index);
    calls_close++;
    return failure == CLOSE ? AVERROR(EFAULT) - calls_close : codec_close(st);
}

static void trace_timings(AVFormatContext *ic, int64_t offset)
{
    printf("timings %"PRId64"\n", offset);
    estimate_timings(ic, offset);
}

#define avcodec_parameters_to_context trace_to
#define parameters_from_context trace_from
#define compute_chapters_end trace_chapters
#define av_cpb_properties_alloc trace_cpb
#define av_packet_side_data_add trace_add
#define av_free trace_free
#define codec_close trace_close
#define estimate_timings trace_timings
#include "finish_stock.inc"
#include "finish_open.inc"
#include "finish_host.h"
#undef avcodec_parameters_to_context
#undef av_free

static int surface;

static void logging(void *ctx, int level, const char *fmt, va_list args)
{
    if (strstr(fmt, "Could not find codec parameters") || strstr(fmt, "After avformat_find_stream_info"))
        vprintf(fmt, args);
}

static void snapshot(AVFormatContext *ic, const char *stage, int status)
{
    printf("%s %d duration %"PRId64" method %d\n", stage, status, ic->duration, ic->duration_estimation_method);
    for (unsigned i = 0; i < ic->nb_streams; i++) {
        AVStream *s = ic->streams[i];
        FFStream *st = ffstream(s);
        AVCodecContext *c = st->avctx;
        printf("stream %u tag %u bits %d disp %d avg %d/%d r %d/%d par %d/%d sar %d/%d "
               "fmt %d init %d info %d bsf %d codec %d side %d\n", i, c->codec_tag, c->bits_per_coded_sample,
               s->disposition, s->avg_frame_rate.num, s->avg_frame_rate.den, s->r_frame_rate.num,
               s->r_frame_rate.den, s->codecpar->framerate.num, s->codecpar->framerate.den,
               s->sample_aspect_ratio.num, s->sample_aspect_ratio.den, s->codecpar->format,
               st->avctx_inited, !!st->info, !!st->extract_extradata.bsf, avcodec_is_open(c),
               s->codecpar->nb_coded_side_data);
    }
    for (unsigned i = 0; i < ic->nb_chapters; i++)
        printf("chapter %u %"PRId64"\n", i, ic->chapters[i]->end);
    for (unsigned i = 0; i < ic->nb_stream_groups; i++) {
        AVStreamGroup *g = ic->stream_groups[i];
        if (g->type == AV_STREAM_GROUP_PARAMS_LCEVC)
            printf("group %u %d %d\n", i, g->params.lcevc->width, g->params.lcevc->height);
    }
}

static void run(AVFormatContext *ic, int64_t probe, int incoming, int cleanup_only)
{
    int ret = incoming;
    uint64_t result;
    calls_to = calls_from = calls_close = 0;
    if (!cleanup_only) {
        if (surface) {
            av_assert0(vive_demux_finish_finish((uintptr_t)ic, 73, probe, ret, &result));
            ret = (int)result;
        } else
            ret = stock_finish(ic, 73, probe, ret);
        snapshot(ic, "finish", ret);
    }
    if (surface) {
        av_assert0(vive_demux_finish_cleanup((uintptr_t)ic, ret, 23, &result));
        ret = (int)result;
    } else
        ret = stock_cleanup(ic, ret, 23);
    snapshot(ic, "cleanup", ret);
    av_assert0(!pending_cpb);
    if (ic->pb) {
        uint8_t *data;
        avio_close_dyn_buf(ic->pb, &data);
        av_free(data);
        ic->pb = NULL;
    }
    avformat_free_context(ic);
}

static AVFormatContext *context(FFInputFormat *format)
{
    AVFormatContext *ic = avformat_alloc_context();
    ic->iformat = &format->p;
    return ic;
}

static void video_case(int k, FFInputFormat *format)
{
    AVFormatContext *ic = context(format);
    AVStream *s = avformat_new_stream(ic, NULL);
    FFStream *st = ffstream(s);
    AVCodecContext *c = st->avctx;
    c->codec_type = AVMEDIA_TYPE_VIDEO;
    c->codec_id = k == 4 ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_RAWVIDEO;
    c->pix_fmt = k == 5 ? AV_PIX_FMT_NONE : AV_PIX_FMT_YUV420P;
    c->width = 720;
    c->height = 480;
    c->framerate = k == 2 ? (AVRational){0, 1} : (AVRational){30000, 1001};
    if (k == 4)
        st->codec_desc = avcodec_descriptor_get(c->codec_id);
    c->codec_tag = k == 6 ? MKTAG('t','e','s','t') : 0;
    c->bits_per_coded_sample = k == 7 ? 8 : 0;
    st->display_aspect_ratio = (AVRational){4, 3};
    s->time_base = k == 3 ? (AVRational){1, 10} : (AVRational){1, 1000};
    st->info->codec_info_duration_fields = k == 8 ? INT64_MAX : 120;
    st->info->codec_info_duration = k == 9 ? -1 : k == 10 ? INT64_MAX / 2 : k == 11 ? 1974 : 2001;
    if (k == 15) {
        s->time_base.den = -1000;
        st->info->codec_info_duration_fields = -1;
    }
    if (k == 16)
        st->info->codec_info_duration_fields = -1;
    if (k == 17)
        st->info->codec_info_duration_fields = 0;
    if (k >= 18) {
        st->info->codec_info_duration_fields = 24 + k * 3;
        st->info->codec_info_duration = 537 + (k * 827) % 1800;
    }
    if (k == 12)
        s->avg_frame_rate = (AVRational){17, 3};
    if (k == 13)
        s->r_frame_rate = (AVRational){13, 4};
    if (k == 14)
        st->display_aspect_ratio.den = 0;
    av_assert0(avcodec_parameters_from_context(s->codecpar, c) == 0);
    st->avctx_inited = 1;
    AVStreamGroup *g = avformat_stream_group_create(ic, AV_STREAM_GROUP_PARAMS_LCEVC, NULL);
    av_assert0(g && avformat_stream_group_add_stream(g, s) == 0);
    g->params.lcevc->width = k % 2 ? 9 : 0;
    g->params.lcevc->height = k % 3 ? 7 : 0;
    av_assert0(avformat_stream_group_create(ic, AV_STREAM_GROUP_PARAMS_TILE_GRID, NULL));
    printf("case video %d\n", k);
    run(ic, 0, -9, 0);
}

static void audio_case(int k, FFInputFormat *format)
{
    AVFormatContext *ic = context(format);
    for (int i = 0; i < 3; i++) {
        AVStream *s = avformat_new_stream(ic, NULL);
        FFStream *st = ffstream(s);
        AVCodecContext *c = st->avctx;
        c->codec_type = AVMEDIA_TYPE_AUDIO;
        c->codec_id = AV_CODEC_ID_PCM_S16LE;
        c->sample_fmt = AV_SAMPLE_FMT_S16;
        c->sample_rate = 48000;
        av_channel_layout_default(&c->ch_layout, 2);
        c->bits_per_coded_sample = i == 1 ? 7 : 0;
        c->audio_service_type = (k + i) % 9;
        s->disposition = 17;
        av_assert0(avcodec_parameters_from_context(s->codecpar, c) == 0);
        st->avctx_inited = (k == 1 || failure == TO) ? 0 : (i != 1 || failure == FROM);
        if (!st->avctx_inited)
            s->codecpar->format = AV_SAMPLE_FMT_NONE;
        if (k == 2 && i == 2) {
            c->sample_rate = 0;
            s->codecpar->sample_rate = 0;
        }
        c->rc_buffer_size = i == 0 ? 1024 : 0;
        c->rc_min_rate = i == 0 ? 299 : i == 2 ? -11 : 0;
        c->rc_max_rate = i == 0 ? 400 : -22;
        s->duration = 1000 + i;
        st->info->duration_error = av_mallocz(2 * sizeof(*st->info->duration_error));
        av_assert0(av_bsf_get_null_filter(&st->extract_extradata.bsf) == 0);
        if (k == 3 || failure == CLOSE)
            av_assert0(avcodec_open2(c, avcodec_find_decoder(c->codec_id), NULL) == 0);
    }
    if (k == 11) {
        FFStream *s = ffstream(ic->streams[1]);
        av_freep(&s->info->duration_error);
        av_freep(&s->info);
    }
    ic->duration = 2000000;
    av_assert0(avpriv_new_chapter(ic, 2, (AVRational){1, 1000}, 500, AV_NOPTS_VALUE, NULL));
    av_assert0(avpriv_new_chapter(ic, 1, (AVRational){1, 1000}, 0, AV_NOPTS_VALUE, NULL));
    av_assert0(avio_open_dyn_buf(&ic->pb) == 0);
    printf("case audio %d failure %d\n", k, failure);
    run(ic, k % 2, k % 2 ? -11 : 3, k == 11 || k == 12);
}

int main(int argc, char **argv)
{
    FFInputFormat format = { .p.name = "finish_test", .p.flags = AVFMT_NOFILE };
    av_log_set_callback(logging);
    surface = argc > 1 && !strcmp(argv[1], "surface");
    for (int k = 0; k < 43; k++) {
        format.flags_internal = k % 2 ? FF_INFMT_FLAG_PREFER_CODEC_FRAMERATE : 0;
        video_case(k, &format);
    }
    for (int k = 0; k < 9; k++)
        audio_case(k, &format);
    for (failure = TO; failure <= CLOSE; failure++)
        audio_case(10, &format);
    failure = CLOSE;
    audio_case(11, &format);
    audio_case(12, &format);
    failure = OK;
    for (int ret = -1; ret <= 1; ret++) {
        printf("case empty %d\n", ret);
        run(context(&format), 0, ret, 0);
    }
    return 0;
}
