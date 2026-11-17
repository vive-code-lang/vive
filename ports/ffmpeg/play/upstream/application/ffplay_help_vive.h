/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "vive_ffplay_application.h"
#include "ffplay_application_abi.h"

bool ffplay_help_log(const uint8_t *text, size_t n)
{
    av_log(NULL, AV_LOG_INFO, "%.*s", (int)n, (const char *)text);
    return true;
}
bool ffplay_help_program(const uint8_t *prefix, size_t n, const uint8_t *suffix, size_t m)
{
    av_log(NULL, AV_LOG_INFO, "%.*s%s%.*s", (int)n, (const char *)prefix,
           program_name, (int)m, (const char *)suffix);
    return true;
}
bool ffplay_help_output(const uint8_t *text, size_t n)
{
    fwrite(text, 1, n, stdout);
    return true;
}
bool ffplay_help_logger(void)
{
    av_log_set_callback(log_callback_help);
    return true;
}
bool ffplay_help_expert_flag(uint64_t *flag)
{
    *flag = OPT_EXPERT;
    return true;
}
bool ffplay_help_options(uint64_t required, uint64_t rejected, const uint8_t *title, size_t n)
{
    show_help_options(options, (const char *)title, (int)required, (int)rejected);
    return true;
}
bool ffplay_help_classes(uint64_t *codec, uint64_t *format, uint64_t *filter,
                         uint64_t *decoding, uint64_t *filtering)
{
    *codec = (uintptr_t)avcodec_get_class();
    *format = (uintptr_t)avformat_get_class();
    *filter = (uintptr_t)avfilter_get_class();
    *decoding = AV_OPT_FLAG_DECODING_PARAM;
    *filtering = AV_OPT_FLAG_FILTERING_PARAM;
    return true;
}
bool ffplay_help_children(uint64_t cls, uint64_t flags)
{
    show_help_children((const AVClass *)(uintptr_t)cls, (int)flags);
    return true;
}
