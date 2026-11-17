/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "libavutil/opt.h"
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct Numbers {
    const AVClass *class;
    uint64_t storage;
} Numbers;
#define O(name, type, lo, hi) {name, NULL, offsetof(Numbers, storage), type, {.i64 = 0}, lo, hi}
static const AVOption options[] = {
    O("flags", AV_OPT_TYPE_FLAGS, -1, UINT_MAX), O("int", AV_OPT_TYPE_INT, INT_MIN, INT_MAX),
    O("uint", AV_OPT_TYPE_UINT, 0, UINT_MAX), O("i64", AV_OPT_TYPE_INT64, -DBL_MAX, DBL_MAX),
    O("u64", AV_OPT_TYPE_UINT64, 0, DBL_MAX), O("float", AV_OPT_TYPE_FLOAT, -DBL_MAX, DBL_MAX),
    O("double", AV_OPT_TYPE_DOUBLE, -DBL_MAX, DBL_MAX), O("ratio", AV_OPT_TYPE_RATIONAL, -DBL_MAX, DBL_MAX),
    O("rate", AV_OPT_TYPE_VIDEO_RATE, -DBL_MAX, DBL_MAX), O("duration", AV_OPT_TYPE_DURATION, -DBL_MAX, DBL_MAX),
    O("pixel", AV_OPT_TYPE_PIXEL_FMT, -1, INT_MAX), O("sample", AV_OPT_TYPE_SAMPLE_FMT, -1, INT_MAX),
    O("bool", AV_OPT_TYPE_BOOL, -1, 1), O("window", AV_OPT_TYPE_INT, -3.5, 4.25),
    O("image", AV_OPT_TYPE_IMAGE_SIZE, 0, INT_MAX), {NULL}
};
static const AVClass descriptor = {.class_name = "numbers", .option = options,
    .version = LIBAVUTIL_VERSION_INT};

static int show_effects;

static void observe(Numbers *obj, const char *name, int set, int flags)
{
    int64_t iv = INT64_C(0x1234567812345678);
    double dv = av_int2double(UINT64_C(0x3fe4000000000001));
    AVRational q = {137, 971};
    feclearexcept(FE_ALL_EXCEPT);
    int a = av_opt_get_int(obj, name, 0, &iv);
    int af = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    int b = av_opt_get_double(obj, name, 0, &dv);
    int bf = fetestexcept(FE_ALL_EXCEPT);
    feclearexcept(FE_ALL_EXCEPT);
    int c = av_opt_get_q(obj, name, 0, &q);
    int cf = fetestexcept(FE_ALL_EXCEPT);
    if (show_effects) {
        printf("%d/%x %016" PRIx64 " %d/%x %016" PRIx64 " %d/%x %016" PRIx64 " %d/%x %d/%d\n",
               set, flags, obj->storage, a, af, (uint64_t)iv, b, bf, av_double2int(dv), c, cf, q.num, q.den);
    } else {
        printf("%d %016" PRIx64 " %d %016" PRIx64 " %d %016" PRIx64 " %d %d/%d\n",
               set, obj->storage, a, (uint64_t)iv, b, av_double2int(dv), c, q.num, q.den);
    }
}

int main(int argc, char **argv)
{
    show_effects = argc == 2 && !strcmp(argv[1], "--effects");
    const int rounding[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    const uint64_t binary[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0xbfe0000000000000), UINT64_C(0x3ff8000000000000),
        UINT64_C(0xc00c000000000000), UINT64_C(0x4011000000000000), UINT64_C(0x3ff0000000000001),
        UINT64_C(0x41efffffffe00000), UINT64_C(0x41effffffff00000), UINT64_C(0x41f0000000000000),
        UINT64_C(0x43dfffffffffffff), UINT64_C(0x43e0000000000000), UINT64_C(0x43e0000000000001),
        UINT64_C(0x43efffffffffffff), UINT64_C(0x43f0000000000000), UINT64_C(0xc3e0000000000000),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000), UINT64_C(0x7ff8000000000042),
        UINT64_C(0x7ff000000000007b)
    };
    const int64_t integers[] = {INT64_MIN, INT64_MAX, -3, 0, 1, 4294967295, INT64_C(9007199254740993)};
    const AVRational fractions[] = {{0, 0}, {1, 0}, {-1, 0}, {0, 1}, {3, 2}, {3, -2},
                                    {INT_MAX, 7}, {-7, INT_MAX}, {1, INT_MIN}};
    Numbers obj = {.class = &descriptor};
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned m = 0; m < 4; m++) {
        if (fesetround(rounding[m]))
            return 1;
        for (const AVOption *o = options; o->name; o++) {
            for (unsigned i = 0; i < sizeof(binary) / sizeof(*binary); i++) {
                obj.storage = UINT64_C(0xd1325476237498aa);
                feclearexcept(FE_ALL_EXCEPT);
                int s = av_opt_set_double(&obj, o->name, av_int2double(binary[i]), 0);
                observe(&obj, o->name, s, fetestexcept(FE_ALL_EXCEPT));
            }
            for (unsigned i = 0; i < sizeof(integers) / sizeof(*integers); i++) {
                obj.storage = UINT64_C(0xd1325476237498aa);
                feclearexcept(FE_ALL_EXCEPT);
                int s = av_opt_set_int(&obj, o->name, integers[i], 0);
                observe(&obj, o->name, s, fetestexcept(FE_ALL_EXCEPT));
            }
            for (unsigned i = 0; i < sizeof(fractions) / sizeof(*fractions); i++) {
                obj.storage = UINT64_C(0xd1325476237498aa);
                feclearexcept(FE_ALL_EXCEPT);
                int s = av_opt_set_q(&obj, o->name, fractions[i], 0);
                observe(&obj, o->name, s, fetestexcept(FE_ALL_EXCEPT));
            }
        }
    }
    return 0;
}
