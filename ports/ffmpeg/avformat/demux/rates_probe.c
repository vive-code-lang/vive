/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after the original or checked rate functions in a test demux.c. */
#include <fenv.h>

static int test_mode, test_case, test_step;
static void rate_record(int type, const void *value, size_t len)
{
    uint32_t head[] = {type, test_mode, test_case, test_step, len};
    fwrite(head,sizeof(head),1,stdout); fwrite(value,len,1,stdout);
}

static void rate_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (!strcmp(fmt,"rfps: %f %f\n")) {
        double pair[2]; pair[0] = va_arg(args,double); pair[1] = va_arg(args,double);
        rate_record(6,pair,sizeof(pair));
    } else if (!strcmp(fmt,"Setting avg frame rate based on r frame rate\n")) {
        uint64_t event = 1; rate_record(7,&event,sizeof(event));
    }
}

static AVFormatContext *rates_context(void)
{
    static const FFInputFormat format = {.p.name="test-rates"};
    AVFormatContext *s = avformat_alloc_context(); if (!s) abort();
    s->iformat = &format.p;
    for (int i = 0; i < 2; i++) {
        AVStream *st = avformat_new_stream(s,NULL); if (!st) abort();
        FFStream *sti = ffstream(st);
        st->codecpar->codec_type = i ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
        st->codecpar->codec_id = i ? AV_CODEC_ID_PCM_S16LE : AV_CODEC_ID_H264;
        sti->avctx->codec_id = st->codecpar->codec_id; sti->codec_desc = avcodec_descriptor_get(sti->avctx->codec_id);
        st->time_base = (AVRational){1,90000};
    }
    return s;
}

static void record_rate(AVStream *st, int result)
{
    FFStreamInfo *info = ffstream(st)->info;
    int64_t v[] = {result, fetestexcept(FE_ALL_EXCEPT), info->last_dts, info->duration_gcd,
                   info->duration_count, info->rfps_duration_sum, !!info->duration_error,
                   st->r_frame_rate.num,st->r_frame_rate.den,st->avg_frame_rate.num,st->avg_frame_rate.den};
    rate_record(3,v,sizeof(v));
    if (info->duration_error) rate_record(4,info->duration_error,2*sizeof(*info->duration_error));
}

static void rate_admission(void)
{
    AVFormatContext *s = rates_context(); AVStream *st = s->streams[0]; FFStream *sti = ffstream(st);
    static const enum AVCodecID ids[] = {AV_CODEC_ID_MPEG2VIDEO,AV_CODEC_ID_H264,AV_CODEC_ID_GIF,AV_CODEC_ID_HEVC,AV_CODEC_ID_VP9};
    static const int hz[] = {0,4,5,8,50,100,101,1000};
    int rates[MAX_STD_TIMEBASES];
    for (int j = 0; j < MAX_STD_TIMEBASES; j++) rates[j] = get_std_framerate(j);
    rate_record(1,rates,sizeof(rates));
    for (int id = 0; id < FF_ARRAY_ELEMS(ids); id++) for (int flags=0; flags<16; flags++) for (int k=0; k<FF_ARRAY_ELEMS(hz); k++) {
        sti->avctx->codec_id = ids[id]; sti->codec_desc = flags & 1 ? avcodec_descriptor_get(ids[id]) : NULL;
        s->ctx_flags = flags & 2 ? AVFMTCTX_NOHEADER : 0;
        st->codecpar->codec_type = flags & 4 ? AVMEDIA_TYPE_AUDIO : AVMEDIA_TYPE_VIDEO;
        sti->avctx->codec_tag = flags & 8 ? MKTAG('m','p','4','v') : 0;
        sti->avctx->framerate = (AVRational){hz[k],1}; st->time_base = (AVRational){1,25};
        int outcome[] = {id,flags,k,tb_unreliable(s,st)};
        rate_record(2,outcome,sizeof(outcome));
    }
    avformat_free_context(s);
}

static void rate_history(int scenario)
{
    AVFormatContext *s = rates_context(); AVStream *st = s->streams[0]; FFStreamInfo *info = ffstream(st)->info;
    int64_t ts = scenario == 2 ? RELATIVE_TS_BASE : scenario == 3 ? -17590 : scenario == 4 ? (INT64_C(1)<<55) : 0;
    if (scenario == 5) st->time_base = (AVRational){1001,24000};
    if (scenario == 6) st->avg_frame_rate = (AVRational){48,1};
    if (scenario == 7) st->r_frame_rate = (AVRational){30000,1001};
    if (scenario == 8) info->codec_info_duration = 3027;
    if (scenario == 9) info->rfps_duration_sum = INT64_MAX-5000;
    if (scenario == 10) st->time_base = (AVRational){1,48001};
    if (scenario == 11) st->time_base = (AVRational){2,1000};
    if (scenario == 12) { ts = INT64_C(1) << 60; st->time_base = (AVRational){1,1}; }
    if (scenario == 13) { ts = -2911; st->time_base = (AVRational){1,2}; }
    if (scenario == 14) info->duration_count = INT_MAX - 1;
    for (int i = 0; i < 32; i++) {
        test_step = i;
        ts += (scenario < 6) ? 3003 : 2800 + ((i * 137 + scenario) % 401);
        if (scenario == 2 && i == 13) ts = 1837;
        int64_t stamp = (i == 5) ? AV_NOPTS_VALUE : (i == 11) ? ts - 4005 : ts;
        feclearexcept(FE_ALL_EXCEPT);
        int ret = ff_rfps_add_frame(s,st,stamp);
        record_rate(st,ret);
    }
    test_step = 32; feclearexcept(FE_ALL_EXCEPT); ff_rfps_calculate(s); record_rate(st,0); record_rate(s->streams[1],0);
    avformat_free_context(s);
}

static void rate_allocation(void)
{
    AVFormatContext *s = rates_context(); AVStream *st = s->streams[0]; FFStreamInfo *info = ffstream(st)->info;
    info->last_dts = 0; av_max_alloc(1); feclearexcept(FE_ALL_EXCEPT);
    int ret = ff_rfps_add_frame(s,st,4); av_max_alloc(INT_MAX);
    if (ret != AVERROR(ENOMEM)) abort();
    record_rate(st,ret); avformat_free_context(s);
}

int main(int argc, char **argv)
{
    if (argc > 1) {
        av_log_set_level(AV_LOG_QUIET);
        for (int i=1; i<argc; i++) {
            AVFormatContext *s = NULL;
            if (avformat_open_input(&s,argv[i],NULL,NULL) < 0 || avformat_find_stream_info(s,NULL) < 0) return 2;
            for (unsigned j=0; j<s->nb_streams; j++) {
                AVStream *st = s->streams[j];
                printf("%s %d %d/%d %d/%d %d/%d %"PRId64" %"PRId64"\n", s->iformat->name,st->index,
                       st->r_frame_rate.num,st->r_frame_rate.den,st->avg_frame_rate.num,st->avg_frame_rate.den,
                       st->time_base.num,st->time_base.den,st->duration,st->nb_frames);
            }
            avformat_close_input(&s);
        }
        return ferror(stdout);
    }
    const int modes[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    av_log_set_callback(rate_log); av_log_set_level(AV_LOG_DEBUG);
    for (test_mode = 0; test_mode < FF_ARRAY_ELEMS(modes); test_mode++) {
        if (fesetround(modes[test_mode])) abort();
        test_case = 0; test_step = 0; rate_admission();
        for (test_case=1; test_case<=15; test_case++) rate_history(test_case-1);
        test_case = 16; test_step = 0; rate_allocation();
    }
    return ferror(stdout);
}
