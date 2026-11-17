/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "ffmpeg.h"
#include "libavutil/avassert.h"
#include "libavutil/avstring.h"
#include "libavutil/bprint.h"
#include "libavutil/mem.h"
#include <errno.h>
#include <sys/resource.h>

#undef CONFIG_QSV
#undef CONFIG_VAAPI
#undef HAVE_SETRLIMIT
#undef CONFIG_SWSCALE
#undef CONFIG_SWRESAMPLE
#define CONFIG_VAAPI 1
#define CONFIG_QSV 1
#define HAVE_SETRLIMIT (OPTION_TEST_PROFILE != 0)
#define CONFIG_SWSCALE (OPTION_TEST_PROFILE & 1)
#define CONFIG_SWRESAMPLE (OPTION_TEST_PROFILE & 2)

static void *tracked[32];
static unsigned released[32];
static int ntracked, parsed_specs, create_calls, lookup_calls, fail_string, destroyed_prefix;
static int limit_calls;
#if HAVE_SETRLIMIT
static int soft_limit, hard_limit, limit_error;
#endif
static int help_lines, help_classes;
static void *last_prefix;
static char last_spec[128];
static HWDevice device;

static void *track(void *pointer)
{
    av_assert0(pointer && ntracked < FF_ARRAY_ELEMS(tracked));
    tracked[ntracked++] = pointer;
    return pointer;
}
static void count_freep(void *slot)
{
    void *ptr;
    memcpy(&ptr, slot, sizeof(ptr));
    for (int i = 0; i < ntracked; i++)
        if (ptr && ptr == tracked[i])
            released[i]++;
    av_freep(slot);
}
static void count_spec(StreamSpecifier *spec)
{
    parsed_specs++;
    stream_specifier_uninit(spec);
}
static enum AVHWDeviceType next_device(enum AVHWDeviceType type)
{
    switch (type) {
    case AV_HWDEVICE_TYPE_NONE: return AV_HWDEVICE_TYPE_CUDA;
    case AV_HWDEVICE_TYPE_CUDA: return AV_HWDEVICE_TYPE_VIDEOTOOLBOX;
    default: return AV_HWDEVICE_TYPE_NONE;
    }
}
static int create_device(const char *spec, HWDevice **out)
{
    av_assert0(!out);
    create_calls++;
    av_strlcpy(last_spec, spec, sizeof(last_spec));
    return strstr(spec,"fails") ? AVERROR(EIO) : 0;
}
static HWDevice *lookup_device(const char *name)
{
    lookup_calls++;
    return !strcmp(name,"named") ? &device : NULL;
}
static char *format_device(const char *format, ...)
{
    if (fail_string) return NULL;
    AVBPrint print;
    va_list args;
    char *text;
    av_bprint_init(&print, 0, AV_BPRINT_SIZE_UNLIMITED);
    va_start(args, format); av_vbprintf(&print, format, args); va_end(args);
    av_assert0(!av_bprint_finalize(&print, &text));
    last_prefix = text;
    return text;
}
static void free_device_arg(void *ptr)
{
    if (ptr && ptr == last_prefix) {
        destroyed_prefix++;
        last_prefix = NULL;
    }
    av_free(ptr);
}

#if HAVE_SETRLIMIT
static int set_cpu_limit(int which, const struct rlimit *rl)
{
    av_assert0(which == RLIMIT_CPU);
    limit_calls++;
    soft_limit = (int)rl->rlim_cur;
    hard_limit = (int)rl->rlim_max;
    if (limit_error) errno = EACCES;
    return limit_error ? -1 : 0;
}
#endif

static void help_section(const OptionDef *definitions, const char *title, int required, int excluded)
{
    av_assert0(definitions == options);
    printf("section %s %d %d\n", title, required, excluded);
    help_lines++;
}
static void help_class(const AVClass *cls, int flags)
{
    av_assert0(cls);
    printf("class %s %d\n", cls->class_name, flags);
    help_classes++;
}

#define av_freep count_freep
#define stream_specifier_uninit count_spec
#define av_hwdevice_iterate_types next_device
#define hw_device_init_from_string create_device
#define hw_device_get_by_name lookup_device
#define av_asprintf format_device
#define av_free free_device_arg
#define setrlimit set_cpu_limit
#define show_help_options help_section
#define show_help_children help_class
#include TARGET_OPTION_SOURCE
#undef show_help_children
#undef show_help_options
#undef setrlimit
#undef av_free
#undef av_asprintf
#undef hw_device_get_by_name
#undef hw_device_init_from_string
#undef av_hwdevice_iterate_types
#undef stream_specifier_uninit
#undef av_freep

static void fill_list(SpecifierOptList *list, int n, int strings, int per_stream)
{
    list->opt = track(av_calloc(n, sizeof(*list->opt)));
    list->nb_opt = n;
    list->type = strings ? OPT_TYPE_STRING : OPT_TYPE_INT;
    for (int i = 0; i < n; i++) {
        SpecifierOpt *opt = &list->opt[i];
        opt->specifier = track(av_strdup(per_stream ? "m:language:eng" : ""));
        if (per_stream)
            av_assert0(!stream_specifier_parse(&opt->stream_spec, opt->specifier, 0, NULL));
        if (strings)
            opt->u.str = track(av_strdup("option string"));
        else
            opt->u.i = 17;
    }
}

static void cleanup(void)
{
    OptionsContext o;
    init_options(&o);
    o.format = track(av_strdup("matroska"));
    fill_list(&o.codec_names, 2, 1, 1);
    fill_list(&o.audio_channels, 1, 0, 1);
    fill_list(&o.dump_attachment, 1, 1, 0);
    o.nb_stream_maps = 2;
    o.stream_maps = track(av_calloc(o.nb_stream_maps, sizeof(*o.stream_maps)));
    for (int i=0; i<o.nb_stream_maps; i++)
        o.stream_maps[i].linklabel = track(av_strdup("output-label"));
    o.nb_attachments = 2;
    o.attachments = track(av_calloc(o.nb_attachments, sizeof(*o.attachments)));
    for (int i=0; i<o.nb_attachments; i++)
        o.attachments[i] = track(av_strdup("resource-name"));
    av_dict_set(&o.streamid, "0", "11", 0);
    uninit_options(&o);
    av_assert0(parsed_specs==3);
    av_assert0(!o.codec_names.opt && !o.codec_names.nb_opt &&
               !o.audio_channels.opt && !o.audio_channels.nb_opt &&
               !o.dump_attachment.opt && !o.dump_attachment.nb_opt);
    av_assert0(!o.streamid && !o.stream_maps && !o.attachments && !o.format);
    for (int i=0; i<ntracked; i++) av_assert0(released[i]==1);
    printf("cleanup pointers=%d parsed=%d\n",ntracked,parsed_specs);
    ntracked=0;
}

static void devices(void)
{
    av_assert0(!show_hwaccels(NULL,"hwaccels",NULL));
    av_assert0(opt_init_hw_device(NULL,"init_hw_device","list")==AVERROR_EXIT && !create_calls);
    av_assert0(!opt_init_hw_device(NULL,"init_hw_device","videotoolbox=chosen"));
    av_assert0(!strcmp(last_spec,"videotoolbox=chosen") && create_calls==1);
    av_assert0(!opt_vaapi_device(NULL,"vaapi_device","/dev/renderD128"));
    av_assert0(!strcmp(last_spec,"vaapi:/dev/renderD128") && destroyed_prefix==1);
    av_assert0(opt_qsv_device(NULL,"qsv_device","fails")==AVERROR(EIO));
    av_assert0(!strcmp(last_spec,"qsv=__qsv_device:hw_any,child_device=fails") && destroyed_prefix==2);
    fail_string=1;
    av_assert0(opt_vaapi_device(NULL,"vaapi_device","unused")==AVERROR(ENOMEM));
    av_assert0(create_calls==3 && destroyed_prefix==2);
    av_assert0(opt_filter_hw_device(NULL,"filter_hw_device","missing")==AVERROR(EINVAL));
    av_assert0(!filter_hw_device && lookup_calls==1);
    av_assert0(!opt_filter_hw_device(NULL,"filter_hw_device","named") && filter_hw_device==&device);
    av_assert0(opt_filter_hw_device(NULL,"filter_hw_device","other")==AVERROR(EINVAL));
    av_assert0(filter_hw_device==&device && lookup_calls==2);
    filter_hw_device=NULL;
    printf("devices created=%d prefixes_freed=%d filter_lookups=%d\n",create_calls,destroyed_prefix,lookup_calls);
}

static void help_modes(void)
{
    const char *modes[] = { NULL, "", "long", "full", "unknown" };
    for (int i=0; i<FF_ARRAY_ELEMS(modes); i++) {
        help_lines=help_classes=0;
        show_help_default(modes[i],NULL);
        av_assert0(help_lines==((i==2 || i==3) ? 19 : 9));
        av_assert0(help_classes==(i==3 ? (4+!!CONFIG_SWSCALE+!!CONFIG_SWRESAMPLE) : 0));
        printf("help %d sections=%d classes=%d\n",i,help_lines,help_classes);
    }
}

static void limits(void)
{
    int ret=opt_timelimit(NULL,"timelimit","bad");
#if HAVE_SETRLIMIT
    av_assert0(ret<0 && !limit_calls);
    av_assert0(!opt_timelimit(NULL,"timelimit","0") && soft_limit==0 && hard_limit==1);
    av_assert0(!opt_timelimit(NULL,"timelimit","16") && soft_limit==16 && hard_limit==17);
    limit_error=1;
    av_assert0(!opt_timelimit(NULL,"timelimit","19") && soft_limit==19 && hard_limit==20);
    av_assert0(limit_calls==3);
#else
    av_assert0(!ret && !limit_calls);
#endif
    printf("timelimit supported=%d calls=%d parsed_error=%d\n",!!HAVE_SETRLIMIT,limit_calls,ret);
}

int main(void)
{
    av_log_set_level(AV_LOG_ERROR);
    cleanup(); devices(); help_modes(); limits();
    return 0;
}
