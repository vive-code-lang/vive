/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_timecode.h>

int av_timecode_adjust_ntsc_framenum2(int frame, int fps)
{
    uint64_t adjusted;
    vive_tc_adjust((int64_t)frame, (int64_t)fps, &adjusted);
    return (int)adjusted;
}

uint32_t av_timecode_get_smpte(AVRational rate, int drop, int hh, int mm, int ss, int ff)
{
    uint64_t word;
    vive_tc_smpte((int64_t)rate.num, (int64_t)rate.den, (int64_t)drop,
                  (int64_t)hh, (int64_t)mm, (int64_t)ss, (int64_t)ff, &word);
    return word;
}

uint32_t av_timecode_get_smpte_from_framenum(const AVTimecode *tc, int frame)
{
    uint64_t word;
    vive_tc_frame_smpte((int64_t)tc->rate.num, (int64_t)tc->rate.den, (int64_t)tc->start,
                        tc->flags, tc->fps, (int64_t)frame, &word);
    return word;
}

char *av_timecode_make_string(const AVTimecode *tc, char *buf, int frame)
{
    vive_tc_print_frame((uint8_t *)buf, AV_TIMECODE_STR_SIZE, (int64_t)tc->start,
                        tc->flags, tc->fps, (int64_t)frame);
    return buf;
}

char *av_timecode_make_smpte_tc_string2(char *buf, AVRational rate, uint32_t word,
                                        int prevent_drop, int skip_field)
{
    vive_tc_print_smpte((uint8_t *)buf, AV_TIMECODE_STR_SIZE, (int64_t)rate.num,
                        (int64_t)rate.den, word, prevent_drop, skip_field);
    return buf;
}

char *av_timecode_make_smpte_tc_string(char *buf, uint32_t word, int prevent_drop)
{
    return av_timecode_make_smpte_tc_string2(buf, (AVRational){30, 1}, word, prevent_drop, 1);
}

char *av_timecode_make_mpeg_tc_string(char *buf, uint32_t word)
{
    vive_tc_print_mpeg((uint8_t *)buf, AV_TIMECODE_STR_SIZE, word);
    return buf;
}

int av_timecode_check_frame_rate(AVRational rate)
{
    uint64_t fps, diagnostic;
    vive_tc_rate((int64_t)rate.num, (int64_t)rate.den, 0, &fps, &diagnostic);
    return diagnostic ? -1 : 0;
}

static int initialize_clock(AVTimecode *tc, AVRational rate, int flags, int frame_start, void *log_ctx)
{
    uint64_t fps, diagnostic;
    vive_tc_rate((int64_t)rate.num, (int64_t)rate.den, (uint32_t)flags, &fps, &diagnostic);
    *tc = (AVTimecode){ .start = frame_start, .flags = flags, .rate = rate, .fps = fps };
    switch (diagnostic) {
    case 1:
        av_log(log_ctx, AV_LOG_ERROR, "Valid timecode frame rate must be specified. Minimum value is 1\n");
        return AVERROR(EINVAL);
    case 2:
        av_log(log_ctx, AV_LOG_ERROR, "Drop frame is only allowed with multiples of 30000/1001 FPS\n");
        return AVERROR(EINVAL);
    case 3:
        av_log(log_ctx, AV_LOG_WARNING, "Using non-standard frame rate %d/%d\n", rate.num, rate.den);
    }
    return 0;
}

int av_timecode_init(AVTimecode *tc, AVRational rate, int flags, int frame_start, void *log_ctx)
{
    return initialize_clock(tc, rate, flags, frame_start, log_ctx);
}

int av_timecode_init_from_components(AVTimecode *tc, AVRational rate, int flags, int hh,
                                     int mm, int ss, int ff, void *log_ctx)
{
    uint64_t start;
    int ret = initialize_clock(tc, rate, flags, 0, log_ctx);
    if (ret < 0)
        return ret;
    if (!vive_tc_component_start(tc->fps, flags, (int64_t)hh, (int64_t)mm, (int64_t)ss,
                                  (int64_t)ff, &start))
        return AVERROR(EINVAL);
    tc->start = (int)start;
    return 0;
}

int av_timecode_init_from_string(AVTimecode *tc, AVRational rate, const char *str, void *log_ctx)
{
    uint64_t flags, hh, mm, ss, ff;
    if (!vive_tc_parse((const uint8_t *)str, strlen(str), &flags, &hh, &mm, &ss, &ff)) {
        av_log(log_ctx, AV_LOG_ERROR, "Unable to parse timecode, syntax: hh:mm:ss[:;.]ff\n");
        return AVERROR_INVALIDDATA;
    }
    return av_timecode_init_from_components(tc, rate, flags, (int)hh, (int)mm, (int)ss, (int)ff, log_ctx);
}
