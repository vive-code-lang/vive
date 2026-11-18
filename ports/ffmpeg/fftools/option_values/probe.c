/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include FFTOOLS_FIXTURE_UNIT

#define check(expr) do { if (!(expr)) { fprintf(stderr, "line %d: %s\n", __LINE__, #expr); return 1; } } while (0)

static void dump_options(const char *name, const AVDictionary *dict)
{
    const AVDictionaryEntry *e = NULL;
    while ((e = av_dict_iterate(dict, e)))
        printf("%s %s = [%s]\n", name, e->key, e->value);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    OptionGroup group = {0};
    OptionsContext o;
    init_options(&o);
    o.g = &group;
    check(opt_audio_codec(&o, "acodec", "flac") >= 0);
    check(opt_video_codec(&o, "vcodec", "mpeg4") >= 0);
    check(opt_subtitle_codec(&o, "scodec", "ass") >= 0);
    check(opt_data_codec(&o, "dcodec", "copy") >= 0);
    check(opt_video_frames(&o, "vframes", "2") >= 0);
    check(opt_audio_frames(&o, "aframes", "3") >= 0);
    check(opt_data_frames(&o, "dframes", "4") >= 0);
    check(opt_audio_filters(&o, "af", "anull") >= 0);
    check(opt_video_filters(&o, "vf", "hflip") >= 0);
    check(opt_audio_qscale(&o, "aq", "3") >= 0);
    check(opt_qscale(&o, "qscale", "3.5") >= 0);
    check(opt_qscale(&o, "qscale:v:1", "4.75") >= 0);
    check(opt_old2new(&o, "atag", "1234") >= 0);
    check(opt_bitrate(&o, "ab", "48123") >= 0);
    check(opt_bitrate(&o, "b", "99222") >= 0);
    check(opt_bitrate(&o, "b:a:2", "8801") >= 0);
    check(opt_profile(&o, "profile", "3") >= 0);
    check(opt_profile(&o, "profile:a", "1") >= 0);
    check(opt_timecode(&o, "timecode", "00:01:02:03") >= 0);
    av_dict_set(&codec_opts, "unrelated", "local", 0);
    check(opt_default_new(&o, "threads", "4") >= 0);
    check(av_dict_get(codec_opts, "unrelated", NULL, 0) && !av_dict_get(codec_opts, "threads", NULL, 0));
    for (int i = 0; i < o.codec_names.nb_opt; i++)
        printf("codec [%s] = %s\n", o.codec_names.opt[i].specifier, o.codec_names.opt[i].u.str);
    for (int i = 0; i < o.qscale.nb_opt; i++)
        printf("quality [%s] = %.3f\n", o.qscale.opt[i].specifier, (double)o.qscale.opt[i].u.dbl);
    for (int i = 0; i < o.max_frames.nb_opt; i++)
        printf("frames [%s] = %"PRId64"\n", o.max_frames.opt[i].specifier, o.max_frames.opt[i].u.i64);
    for (int i = 0; i < o.filters.nb_opt; i++)
        printf("filter [%s] = %s\n", o.filters.opt[i].specifier, o.filters.opt[i].u.str);
    for (int i = 0; i < o.metadata.nb_opt; i++)
        printf("metadata [%s] = %s\n", o.metadata.opt[i].specifier, o.metadata.opt[i].u.str);
    dump_options("codec option", group.codec_opts);
    dump_options("format option", group.format_opts);

    check(opt_streamid(&o, "streamid", "123456789012345:1") == AVERROR(EINVAL));
    check(opt_streamid(&o, "streamid", "01:1234567890123456789") >= 0);
    check(opt_streamid(&o, "streamid", "3:10:22") >= 0);
    dump_options("streamid", o.streamid);
    check(opt_stats_period(&o, "stats_period", "0.125") >= 0 && stats_period == 125000);
    check(opt_stats_period(&o, "stats_period", "-0.3") == AVERROR(EINVAL));
    check(opt_stats_period(&o, "stats_period", "invalid") < 0 && stats_period == 125000);
    check(opt_recording_timestamp(&o, "timestamp", "2004-11-12T10:11:12Z") >= 0);
    printf("date %s\n", o.metadata.opt[o.metadata.nb_opt-1].u.str);
    check(opt_attach(&o, "attach", "data.bin") >= 0 && o.nb_attachments == 1);
    check(!strcmp(o.attachments[0], "data.bin"));
    GlobalOptionsContext go = {0};
    check(opt_filter_complex(&go, "filter_complex", "anull") >= 0);
    av_max_alloc(1);
    int append = opt_filter_complex(&go, "filter_complex", "volume=0");
    int temporary_key = opt_old2new(&o, "vtag", "1234");
    av_max_alloc(INT_MAX);
    check(append == AVERROR(ENOMEM) && temporary_key == AVERROR(ENOMEM));
    check(go.nb_filtergraphs == 1 && !strcmp(go.filtergraphs[0], "anull"));
    av_freep(&go.filtergraphs[0]);
    av_freep(&go.filtergraphs);
    av_dict_free(&format_opts);
    av_dict_free(&codec_opts);
    av_dict_free(&group.codec_opts);
    av_dict_free(&group.format_opts);
    uninit_options(&o);
    return 0;
}
