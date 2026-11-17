/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_opt_parse_values.h>
#include "libavutil/intfloat.h"

static int opt_set_array(void *obj, void *target, const AVOption *o, const char *val, void *dst);
static int set_string_dict(void *obj, const AVOption *o, const char *val, uint8_t **dst);

typedef struct FFMediaInput {
    void *object, *target, *field;
    const AVOption *option;
    const char *text;
    AVChannelLayout temporary;
    AVRational rate;
} FFMediaInput;

enum FFMediaAssignment { FF_MEDIA_DEFAULT, FF_MEDIA_ELEMENT, FF_MEDIA_RESOLVED };

static int ff_media_parse_input(FFMediaInput *in, enum FFMediaAssignment mode)
{
    const char *s = in->text;
    enum AVOptionType kind = mode == FF_MEDIA_RESOLVED ? in->option->type : TYPE_BASE(in->option->type);
    uint64_t status;
    unsigned count = kind == AV_OPT_TYPE_PIXEL_FMT ? AV_PIX_FMT_NB : AV_SAMPLE_FMT_NB;
    /* Each vocabulary word is at most eight bytes. Longer spellings use
     * the complete original C string at the media parser or integer ABI. */
    size_t length = 0;
    if (s && kind == AV_OPT_TYPE_CHLAYOUT)
        length = strlen(s);
    else if (s && (kind == AV_OPT_TYPE_IMAGE_SIZE || kind == AV_OPT_TYPE_PIXEL_FMT ||
                   kind == AV_OPT_TYPE_SAMPLE_FMT || kind == AV_OPT_TYPE_BOOL))
        length = av_strnlen(s, 9);
    return vive_ff_optparse_assign((uintptr_t)in, kind, s != NULL, mode != FF_MEDIA_DEFAULT, count,
                                  (uint32_t)AVERROR(EINVAL), (uint32_t)AVERROR(ERANGE),
                                  (const uint8_t *)s, length, &status) ? (int32_t)status : AVERROR(EINVAL);
}

static int ff_media_parse_text(void *obj, void *target, const AVOption *o, const char *text,
                               void *field, enum FFMediaAssignment mode)
{
    FFMediaInput in = { .object = obj, .target = target, .field = field, .option = o, .text = text };
    return ff_media_parse_input(&in, mode);
}

static int ff_media_set_text(void *obj, const char *name, const char *text, int flags)
{
    FFMediaInput in = { .object = obj, .text = text };
    uint64_t status;
    return vive_ff_optparse_set((uintptr_t)&in, (uintptr_t)name, (unsigned)flags, &status) ?
           (int32_t)status : AVERROR(EINVAL);
}

static FFMediaInput *media_input(uint64_t state)
{
    return (FFMediaInput *)(uintptr_t)state;
}

bool ff_vive_optparse_resolve(uint64_t state, uint64_t name, uint64_t flags, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)opt_set_init(s->object, (const char *)(uintptr_t)name, flags, 0,
                                    &s->target, &s->option, &s->field);
    return true;
}
bool ff_vive_optparse_resolved(uint64_t state, uint64_t *status)
{
    *status = (uint32_t)ff_media_parse_input(media_input(state), FF_MEDIA_RESOLVED);
    return true;
}
bool ff_vive_optparse_array(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)opt_set_array(s->object, s->target, s->option, s->text, s->field);
    return true;
}

bool ff_vive_optparse_addresses(uint64_t state, uint64_t *field, uint64_t *raw,
                                uint64_t *spare, uint64_t *low, uint64_t *high)
{
    FFMediaInput *s = media_input(state);
    *field = (uintptr_t)s->field;
    *raw = (uintptr_t)s->text;
    *spare = (uintptr_t)&s->temporary;
    *low = av_double2int(s->option->min);
    *high = av_double2int(s->option->max);
    return true;
}

bool ff_vive_optparse_integer(uint64_t state, uint64_t base, uint64_t *value, uint64_t *complete)
{
    char *end;
    *value = (uint32_t)strtol(media_input(state)->text, &end, base);
    *complete = !*end;
    return true;
}

bool ff_vive_optparse_format(uint64_t state, uint64_t kind, uint64_t *value)
{
    const char *text = media_input(state)->text;
    *value = kind == AV_OPT_TYPE_PIXEL_FMT ? (uint32_t)av_get_pix_fmt(text) : (uint32_t)av_get_sample_fmt(text);
    return true;
}

bool ff_vive_optparse_image(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    int *size = s->field;
    *status = (uint32_t)av_parse_video_size(size, size + 1, s->text);
    return true;
}
bool ff_vive_optparse_rate(uint64_t state, uint64_t assign, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)av_parse_video_rate(assign ? &s->rate : s->field, s->text);
    return true;
}
bool ff_vive_optparse_write_rate(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)write_number(s->object, s->option, s->field, 1, s->rate.den, s->rate.num);
    return true;
}
bool ff_vive_optparse_color(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)av_parse_color(s->field, s->text, -1, s->object);
    return true;
}
bool ff_vive_optparse_time(uint64_t state, uint64_t *status, uint64_t *value)
{
    int64_t time = 0;
    *status = (uint32_t)av_parse_time(&time, media_input(state)->text, 1);
    *value = (uint64_t)time;
    return true;
}
bool ff_vive_optparse_zero_image(uint64_t state)
{
    memset(media_input(state)->field, 0, 2 * sizeof(int));
    return true;
}
bool ff_vive_optparse_store32(uint64_t state, uint64_t value)
{
    uint32_t n = value;
    memcpy(media_input(state)->field, &n, sizeof(n));
    return true;
}
bool ff_vive_optparse_store64(uint64_t state, uint64_t value)
{
    memcpy(media_input(state)->field, &value, sizeof(value));
    return true;
}

bool ff_vive_optparse_layout_span(uint64_t field, uint64_t *size, uint64_t *map, uint64_t *extent)
{
    const AVChannelLayout *layout = (const AVChannelLayout *)(uintptr_t)field;
    *size = sizeof(*layout);
    *map = layout->order == AV_CHANNEL_ORDER_CUSTOM ? (uintptr_t)layout->u.map : 0;
    *extent = *map ? (size_t)layout->nb_channels * sizeof(*layout->u.map) : 0;
    return true;
}
bool ff_vive_optparse_layout_clear(uint64_t field)
{
    av_channel_layout_uninit((AVChannelLayout *)(uintptr_t)field);
    return true;
}
bool ff_vive_optparse_layout_read(uint64_t field, uint64_t text, uint64_t *status)
{
    *status = (uint32_t)av_channel_layout_from_string((AVChannelLayout *)(uintptr_t)field,
                                                     (const char *)(uintptr_t)text);
    return true;
}
bool ff_vive_optparse_layout_move(uint64_t field, uint64_t temporary)
{
    AVChannelLayout *src = (AVChannelLayout *)(uintptr_t)temporary;
    *(AVChannelLayout *)(uintptr_t)field = *src;
    *src = (AVChannelLayout){ 0 };
    return true;
}

static const char *media_format_spelling(uint64_t kind)
{
    return kind == AV_OPT_TYPE_PIXEL_FMT ? "pixel format" : "sample format";
}

bool ff_vive_optparse_report(uint64_t state, uint64_t kind)
{
    FFMediaInput *s = media_input(state);
    /* av_log callbacks receive the original format string and its arguments. */
#define MEDIA_ERROR(type) "Unable to parse \"%s\" option value \"%s\" as " type "\n"
    static const char *const errors[] = {
        [AV_OPT_TYPE_IMAGE_SIZE] = MEDIA_ERROR("image size"), [AV_OPT_TYPE_VIDEO_RATE] = MEDIA_ERROR("video rate"),
        [AV_OPT_TYPE_DURATION] = MEDIA_ERROR("duration"), [AV_OPT_TYPE_COLOR] = MEDIA_ERROR("color"),
        [AV_OPT_TYPE_BOOL] = MEDIA_ERROR("boolean"), [AV_OPT_TYPE_CHLAYOUT] = MEDIA_ERROR("channel layout"),
    };
    if (kind == AV_OPT_TYPE_PIXEL_FMT || kind == AV_OPT_TYPE_SAMPLE_FMT)
        av_log(s->object, AV_LOG_ERROR, MEDIA_ERROR("%s"), s->option->name, s->text, media_format_spelling(kind));
    else if (kind)
        av_log(s->object, AV_LOG_ERROR, errors[kind], s->option->name, s->text);
    else
        av_log(s->object, AV_LOG_ERROR, "Invalid option type.\n");
#undef MEDIA_ERROR
    return true;
}
bool ff_vive_optparse_report_format(uint64_t state, uint64_t kind, uint64_t value, uint64_t low, uint64_t high)
{
    FFMediaInput *s = media_input(state);
    av_log(s->object, AV_LOG_ERROR, "Value %d for parameter '%s' out of %s format range [%d - %d]\n",
           (int32_t)value, s->option->name, media_format_spelling(kind), (int32_t)low, (int32_t)high);
    return true;
}
bool ff_vive_optparse_report_duration(uint64_t state, uint64_t value, uint64_t low, uint64_t high)
{
    FFMediaInput *s = media_input(state);
    av_log(s->object, AV_LOG_ERROR, "Value %f for parameter '%s' out of range [%g - %g]\n",
           av_int2double(value), s->option->name, av_int2double(low), av_int2double(high));
    return true;
}
bool ff_vive_optparse_words(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)set_string_number(s->object, s->target, s->option, s->text, s->field);
    return true;
}
bool ff_vive_optparse_string(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)set_string(s->object, s->option, s->text, s->field);
    return true;
}
bool ff_vive_optparse_binary(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)set_string_binary(s->object, s->option, s->text, s->field);
    return true;
}
bool ff_vive_optparse_dictionary(uint64_t state, uint64_t *status)
{
    FFMediaInput *s = media_input(state);
    *status = (uint32_t)set_string_dict(s->object, s->option, s->text, s->field);
    return true;
}
