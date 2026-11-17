/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include "config.h"
#include <xeve.h>
#include "libavcodec/avcodec.h"
#include "libavutil/cpu.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/pixdesc.h"

enum Event { ALLOC = 1, DEFAULTS, PRESET, CHECK, OPTION, CREATE, SEI, HASH, CHROMA, CPU };
typedef struct Snapshot {
    int events[32], n;
    char logs[768];
} Snapshot;
static Snapshot trace;
static int fail, reply, cpus;
static unsigned char bitstream, instance;
static unsigned cases, successes, errors;

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    size_t used = strlen(trace.logs);
    used += snprintf(trace.logs + used, sizeof(trace.logs) - used, "%d ", level);
    vsnprintf(trace.logs + used, sizeof(trace.logs) - used, fmt, args);
}
static int event(int code)
{
    trace.events[trace.n++] = code;
    return fail == code ? reply : 0;
}
static void *allocation(size_t n)
{
    return event(ALLOC) || n != 16 * 1024 * 1024 ? NULL : &bitstream;
}
static int defaults(XEVE_PARAM *p)
{
    p->w = 257; p->h = 259; p->fps.num = 30; p->fps.den = 1;
    p->codec_bit_depth = 10; p->vbv_bufsize = 91;
    return event(DEFAULTS);
}
static int preset(XEVE_PARAM *p, int profile, int speed, int tune)
{
    p->profile = profile;
    trace.events[trace.n++] = speed * 10 + tune;
    return event(PRESET);
}
static int check(const XEVE_PARAM *p)
{
    return event(CHECK);
}
static int option(XEVE_PARAM *p, const char *key, const char *value)
{
    int rc = event(OPTION);
    if (!strcmp(key, "invalid"))
        return XEVE_ERR_INVALID_ARGUMENT;
    p->qp = atoi(value);
    return rc;
}
static XEVE create(XEVE_CDSC *desc, int *err)
{
    return event(CREATE) ? NULL : &instance;
}
static int config(XEVE handle, int kind, void *buf, int *size)
{
    trace.events[trace.n++] = *size;
    trace.events[trace.n++] = *(int *)buf;
    *size = 7;
    return event(kind == XEVE_CFG_SET_SEI_CMD ? SEI : HASH);
}
static int subsampling(enum AVPixelFormat format, int *h, int *v)
{
    int rc = event(CHROMA);
    return rc ? rc : av_pix_fmt_get_chroma_sub_sample(format, h, v);
}
static int mock_cpu_count(void)
{
    event(CPU);
    return cpus;
}

#define av_malloc allocation
#define av_cpu_count mock_cpu_count
#define av_pix_fmt_get_chroma_sub_sample subsampling
#define xeve_param_default defaults
#define xeve_param_ppt preset
#define xeve_param_check check
#define xeve_param_parse option
#define xeve_create create
#define xeve_config config
#include "libavcodec/libxeve.c"
#define libxeve_init checked_init
#include <xeve_config_adapter.h>
#undef libxeve_init

static int compare(AVCodecContext options, XeveContext initial)
{
    XeveContext a = initial, b = initial;
    options.priv_data = &a;
    memset(&trace, 0, sizeof(trace));
    int x = libxeve_init(&options);
    Snapshot original = trace;
    options.priv_data = &b;
    memset(&trace, 0, sizeof(trace));
    int y = checked_init(&options);
    if (x != y || memcmp(&a, &b, sizeof(a)) || memcmp(&original, &trace, sizeof(trace))) {
        fprintf(stderr, "case %u rc %d/%d, mode %d bf %d pix %d, stage %d, logs %s / %s\n",
                cases, x, y, initial.rc_mode, options.max_b_frames, options.pix_fmt, fail,
                original.logs, trace.logs);
        for (size_t i = 0; i < sizeof(a); i++)
            if (((uint8_t *)&a)[i] != ((uint8_t *)&b)[i]) {
                fprintf(stderr, "first differing context byte %zu: %u/%u\n", i, ((uint8_t *)&a)[i], ((uint8_t *)&b)[i]);
                break;
            }
        return 1;
    }
    cases++;
    successes += !x;
    errors += !!x;
    return 0;
}

int main(void)
{
    static const enum AVPixelFormat formats[] = {
        AV_PIX_FMT_YUV420P, AV_PIX_FMT_YUV420P10, AV_PIX_FMT_YUV422P, AV_PIX_FMT_YUV444P,
        AV_PIX_FMT_GRAY8, AV_PIX_FMT_RGB24, AV_PIX_FMT_NONE,
    };
    static const int64_t rates[] = {
        0, 1234567, -1999, INT64_MIN, (int64_t)INT_MAX * 1000 + 999,
        ((int64_t)INT_MAX + 1) * 1000, INT64_MAX
    };
    static const int bframes[] = { -1, 0, 1, 2, 3, 7, 15, 16 };
    static const int threads[] = { -1, 0, 1, XEVE_MAX_THREADS, XEVE_MAX_THREADS + 1 };
    av_log_set_callback(log_message);
    XeveContext cfg = { .profile_id = 1, .preset_id = 2, .tune_id = 2, .qp = 31, .crf = 27,
                        .hash = 1, .sei_info = 1 };
    AVCodecContext av = { .width = 127, .height = 65, .pix_fmt = AV_PIX_FMT_YUV420P,
                          .gop_size = 8, .max_b_frames = 3, .framerate = { 30000, 1001 } };
    av_dict_set(&cfg.xeve_params, "qp", "7", 0);
    av_dict_set(&cfg.xeve_params, "invalid", "on", 0);
    av_dict_set(&cfg.xeve_params, "after", "8", 0);
    for (int i = 0; i < 8192; i++) {
        unsigned v = i * 1103515245U + 12345U;
        fail = 0;
        cfg.rc_mode = (v >> 22) % 4;
        cpus = (v >> 24) % 20 + 1;
        av.thread_count = threads[(v >> 3) % FF_ARRAY_ELEMS(threads)];
        av.pix_fmt = formats[(v >> 6) % FF_ARRAY_ELEMS(formats)];
        av.max_b_frames = bframes[(v >> 10) % FF_ARRAY_ELEMS(bframes)];
        av.bit_rate = rates[(v >> 13) % FF_ARRAY_ELEMS(rates)];
        av.rc_max_rate = rates[(v >> 17) % FF_ARRAY_ELEMS(rates)];
        av.rc_buffer_size = (v & 4) ? 341999 : ((v & 8) ? -1999 : 0);
        av.width = (v & 16) ? 127 : ((v & 32) ? 0 : -5);
        av.height = (v & 64) ? 67 : ((v & 128) ? 0 : -3);
        av.framerate.num = (v & 256) ? 30000 : ((v & 512) ? 0 : -1);
        if (compare(av, cfg))
            return 1;
    }
    av.width = av.height = 64; av.pix_fmt = AV_PIX_FMT_YUV420P10; av.max_b_frames = 3;
    cfg.rc_mode = XEVE_RC_CQP;
    for (fail = ALLOC; fail <= CHROMA; fail++)
        for (reply = -1; reply <= 1; reply += 2)
            if (compare(av, cfg))
                return 1;
    av_dict_free(&cfg.xeve_params);
    printf("%u matching encoder configurations, %u successful and %u refused\n", cases, successes, errors);
    return 0;
}
