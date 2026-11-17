/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

static const char *const context_help_titles[] = {
    "Print help / information / capabilities:",
    "Advanced information / capabilities:",
    "Global options (affect whole program "
                      "instead of just one file):",
    "Advanced global options:",
    "Per-file options (input and output):",
    "Advanced per-file options (input and output):",
    "Per-file options (input-only):",
    "Advanced per-file options (input-only):",
    "Per-file options (output-only):",
    "Advanced per-file options (output-only):",
    "Per-stream options:",
    "Advanced per-stream options:",
    "Video options:",
    "Advanced Video options:",
    "Audio options:",
    "Advanced Audio options:",
    "Subtitle options:",
    "Advanced Subtitle options:",
    "Data stream options:",
};

bool voc_help_first(uint64_t name, uint64_t *value)
{
    *value = *(const unsigned char *)(uintptr_t)name;
    return true;
}

bool voc_help_long(uint64_t name, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)name, "long");
    return true;
}

bool voc_help_full(uint64_t name, uint64_t *yes)
{
    *yes = !strcmp((const char *)(uintptr_t)name, "full");
    return true;
}

bool voc_help_unknown(uint64_t name)
{
    av_log(NULL, AV_LOG_ERROR, "Unknown help option '%s'.\n", (const char *)(uintptr_t)name);
    return true;
}

bool voc_help_usage(void)
{
    show_usage();
    return true;
}

bool voc_help_intro(void)
{
    printf("Getting help:\n"
               "    -h      -- print basic options\n"
               "    -h long -- print more options\n"
               "    -h full -- print all options (including all format and codec specific options, very long)\n"
               "    -h type=name -- print all options for the named decoder/encoder/demuxer/muxer/filter/bsf/protocol\n"
               "    See man %s for detailed description of the options.\n"
               "\n"
               "Per-stream options can be followed by :<stream_spec> to apply that option to specific streams only. "
               "<stream_spec> can be a stream index, or v/a/s for video/audio/subtitle (see manual for full syntax).\n"
               "\n", program_name);
    return true;
}

bool voc_help_flags(uint64_t *exit_flag, uint64_t *expert, uint64_t *file, uint64_t *input, uint64_t *output, uint64_t *stream, uint64_t *video, uint64_t *audio, uint64_t *sub, uint64_t *data)
{
    *exit_flag = OPT_EXIT;
    *expert = OPT_EXPERT;
    *file = OPT_PERFILE;
    *input = OPT_INPUT;
    *output = OPT_OUTPUT;
    *stream = OPT_FLAG_PERSTREAM;
    *video = OPT_VIDEO;
    *audio = OPT_AUDIO;
    *sub = OPT_SUBTITLE;
    *data = OPT_DATA;
    return true;
}

bool voc_help_section(uint64_t index, uint64_t required, uint64_t excluded)
{
    show_help_options(options, context_help_titles[index], (int)required, (int)excluded);
    return true;
}

bool voc_help_newline(void)
{
    printf("\n");
    return true;
}

bool voc_help_classes(uint64_t *swscale, uint64_t *resample, uint64_t *codec_flags, uint64_t *audio_flags, uint64_t *filter_flags, uint64_t *bsf_flags)
{
    *swscale = CONFIG_SWSCALE;
    *resample = CONFIG_SWRESAMPLE;
    *codec_flags = AV_OPT_FLAG_DECODING_PARAM | AV_OPT_FLAG_ENCODING_PARAM;
    *audio_flags = AV_OPT_FLAG_AUDIO_PARAM;
    *filter_flags = AV_OPT_FLAG_VIDEO_PARAM | AV_OPT_FLAG_AUDIO_PARAM | AV_OPT_FLAG_FILTERING_PARAM;
    *bsf_flags = AV_OPT_FLAG_VIDEO_PARAM | AV_OPT_FLAG_AUDIO_PARAM | AV_OPT_FLAG_BSF_PARAM;
    return true;
}

bool voc_help_class(uint64_t index, uint64_t flags)
{
    const AVClass *cls;
    switch (index) {
    case 0: cls = avcodec_get_class(); break;
    case 1: cls = avformat_get_class(); break;
    #if CONFIG_SWSCALE
    case 2: cls = sws_get_class(); break;
    #endif
    #if CONFIG_SWRESAMPLE
    case 3: cls = swr_get_class(); break;
    #endif
    case 4: cls = avfilter_get_class(); break;
    default: cls = av_bsf_get_class(); break;
    }
    show_help_children(cls, (int)flags);
    return true;
}
