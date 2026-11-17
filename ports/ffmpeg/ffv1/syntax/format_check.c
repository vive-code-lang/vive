/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Called by check.c with both genuine FFV1 parse_header entry points linked. */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/ffv1.h"
int stock_ff_ffv1_parse_header(FFV1Context *, RangeCoder *, uint8_t *);

typedef struct FormatResult {
    int status, format, packed, wide;
    int messages, level;
    char message[96];
} FormatResult;

static FormatResult *record;
static AVCodecContext avctx;
static FFV1Context f;

static void collect_log(void *ctx, int level, const char *msg, va_list args)
{
    record->messages++;
    record->level = level;
    vsnprintf(record->message, sizeof(record->message), msg, args);
}

static FormatResult select_format(int stock, int prior, int packed, int wide)
{
    FormatResult result = {0};
    record = &result;
    f.pix_fmt = prior;
    f.packed_at_lsb = packed;
    f.use32bit = wide;
    /* In v3 the global header has already set all format fields. */
    RangeCoder coder = {0};
    uint8_t state[CONTEXT_SIZE] = {0};
    result.status = stock ? stock_ff_ffv1_parse_header(&f, &coder, state) : ff_ffv1_parse_header(&f, &coder, state);
    result.format = f.pix_fmt;
    result.packed = f.packed_at_lsb;
    result.wide = f.use32bit;
    record = NULL;
    return result;
}

int ff1_check_formats(void)
{
    int cases = 0, ok = 0, quiet = 0, logged = 0;
    int formats[AV_PIX_FMT_NB] = {0};
    static const int previous[] = { AV_PIX_FMT_NONE, AV_PIX_FMT_RGB24 };
    static const int states[][2] = { {0, 0}, {0, 1}, {1, 0}, {1, 1}, {3, 7} };
    f.avctx = &avctx;
    f.version = 3;
    av_log_set_callback(collect_log);

    for (int space = -1; space <= 2; space++)
    for (int depth = -2; depth <= 34; depth++)
    for (int chroma = 0; chroma <= 1; chroma++)
    for (int hs = 0; hs <= 4; hs++)
    for (int vs = 0; vs <= 4; vs++)
    for (int alpha = 0; alpha <= 1; alpha++)
    for (int flt = 0; flt <= 1; flt++) {
        f.colorspace = space;
        avctx.bits_per_raw_sample = depth < -1 ? INT_MIN : depth == 34 ? INT_MAX : depth;
        f.chroma_planes = chroma;
        f.chroma_h_shift = hs;
        f.chroma_v_shift = vs;
        f.transparency = alpha;
        f.flt = flt;
        for (unsigned p = 0; p < FF_ARRAY_ELEMS(previous); p++)
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(states); i++) {
            FormatResult expected = select_format(1, previous[p], states[i][0], states[i][1]);
            FormatResult actual = select_format(0, previous[p], states[i][0], states[i][1]);
            if (actual.status != expected.status || actual.format != expected.format ||
                actual.packed != expected.packed || actual.wide != expected.wide ||
                actual.messages != expected.messages || actual.level != expected.level ||
                strcmp(actual.message, expected.message)) {
                fprintf(stderr, "space=%d depth=%d chroma=%d shift=%d,%d alpha=%d float=%d old=%d packed=%d wide=%d\n"
                        "stock status=%d format=%d packed=%d wide=%d log=%d/%d [%s]\n"
                        "checked status=%d format=%d packed=%d wide=%d log=%d/%d [%s]\n",
                        space, avctx.bits_per_raw_sample, chroma, hs, vs, alpha, flt, previous[p], states[i][0], states[i][1],
                        expected.status, expected.format, expected.packed, expected.wide, expected.messages, expected.level, expected.message,
                        actual.status, actual.format, actual.packed, actual.wide, actual.messages, actual.level, actual.message);
                return 1;
            }
            cases++;
            if (actual.status == 0) {
                ok++;
                if (p == 0) formats[actual.format] = 1;
            } else if (actual.messages) {
                logged++;
            } else {
                quiet++;
            }
        }
    }
    int selected = 0;
    for (int i = 0; i < AV_PIX_FMT_NB; i++) selected += formats[i];
    printf("FFV1 format differential: %d cases, %d formats, %d successful selections, "
           "%d logged and %d silent errors\n", cases, selected, ok, logged, quiet);
    return 0;
}
