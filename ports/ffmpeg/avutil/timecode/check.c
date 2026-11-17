/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/timecode.h"
#include "libavutil/timecode_internal.h"

static char diagnostic[180];

static void record_log(void *ctx, int level, const char *fmt, va_list args)
{
    vsnprintf(diagnostic, sizeof(diagnostic), fmt, args);
    diagnostic[strcspn(diagnostic, "\n")] = 0;
}

static void state(const char *source, int variant, AVRational rate, int status, const AVTimecode *tc)
{
    printf("%s %d %d/%d: %d %d %u %d/%d %u [%s]\n", source, variant, rate.num, rate.den,
           status, tc->start, tc->flags, tc->rate.num, tc->rate.den, tc->fps, diagnostic);
}

static void buffer(const char *name, char *start, const char *returned)
{
    printf(" %s:%d:", name, start == returned);
    for (unsigned i = 0; i < AV_TIMECODE_STR_SIZE + 2; ++i)
        printf("%02x", (unsigned char)start[i]);
}

int main(void)
{
    const AVRational rates[] = {
        {0,0}, {0,1}, {1,0}, {1,3}, {1,2}, {1,1}, {10,1}, {11,1}, {24,1}, {25,1},
        {30000,1001}, {30,1}, {31,1}, {48,1}, {50,1}, {100,2}, {60000,1001}, {60,1},
        {100,1}, {101,1}, {120,1}, {150,1}, {1000,1}, {1001,1}, {10000,1}, {10001,1},
        {-50,-1}, {50,-1}, {-1,0}, {INT_MAX,1}
    };
    const int counts[] = { INT_MIN + 90, -2592000, -17982, -1800, -1, 0, 1, 17, 1798, 1799, 1800,
                           17981, 17982, 17983, 107892, 2589408, INT_MAX - 90 };
    const struct { int h, m, s, f; } parts[] = {
        {0,0,0,0}, {1,17,23,39}, {23,59,59,1}, {24,60,61,40}, {100,1,2,3},
        {-1,0,0,1}, {0,-1,58,4}, {0,25,-9,-1}, {INT_MAX,59,59,29},
        {596523,13,1,1}, {-596523,13,1,1}, {0,0,1,INT_MAX}
    };
    const char *strings[] = {
        "00:00:00:00", "01:02:03;04", "01:01:01.25", "  +3: -02:+9:-5",
        "00:60:70x150suffix", "1:2:3 40", "-1:2:3:4", "1:2:3:+8",
        "", "1", "1:2:3", "1:2:3:", "1 :2:3:4", ":2:3:4", "1:2::4",
        "arbitrary", "999999999999999999999:0:0:1"
    };
    uint32_t random = 0xc7da801d;
    av_log_set_callback(record_log);
    for (unsigned r = 0; r < sizeof(rates)/sizeof(*rates); ++r) {
        AVRational rate = rates[r];
        printf("rate %d/%d %d\n", rate.num, rate.den, av_timecode_check_frame_rate(rate));
        for (unsigned i = 0; i < sizeof(strings)/sizeof(*strings); ++i) {
            AVTimecode tc;
            memset(&tc, 0xa5, sizeof(tc)); diagnostic[0] = 0;
            int status = av_timecode_init_from_string(&tc, rate, strings[i], NULL);
            state("parse", i, rate, status, &tc);
        }
        for (unsigned i = 0; i < sizeof(parts)/sizeof(*parts); ++i)
            for (unsigned drop = 0; drop < 2; ++drop) {
                AVTimecode tc;
                memset(&tc, 0xa5, sizeof(tc)); diagnostic[0] = 0;
                int status = av_timecode_init_from_components(&tc, rate, drop, parts[i].h,
                                        parts[i].m, parts[i].s, parts[i].f, NULL);
                state("parts", i * 2 + drop, rate, status, &tc);
                printf("pack %d/%d %u %u %08x\n", rate.num, rate.den, i, drop,
                       av_timecode_get_smpte(rate, drop, parts[i].h, parts[i].m,
                                              parts[i].s, parts[i].f));
            }
        for (unsigned flags = 0; flags < 8; ++flags)
            for (unsigned i = 0; i < sizeof(counts)/sizeof(*counts); ++i) {
                AVTimecode tc;
                diagnostic[0] = 0;
                int status = av_timecode_init(&tc, rate, flags, (i & 1) ? 74 : -74, NULL);
                state("init", flags * 32 + i, rate, status, &tc);
                if (status < 0) continue;
                char b[AV_TIMECODE_STR_SIZE + 2];
                memset(b, 0xa5, sizeof(b));
                printf("frame %d/%d %u %d %08x", rate.num, rate.den, flags, counts[i],
                       av_timecode_get_smpte_from_framenum(&tc, counts[i]));
                buffer("time", b, av_timecode_make_string(&tc, b, counts[i]));
                putchar('\n');
            }
        for (unsigned n = 0; n < 120; ++n) {
            random = 1664525 * random + 1013904223;
            uint32_t word = n == 0 ? 0 : n == 1 ? UINT32_MAX : random;
            for (unsigned prevent = 0; prevent < 2; ++prevent)
                for (unsigned skip = 0; skip < 2; ++skip) {
                    unsigned d,h,m,s,f;
                    char b[AV_TIMECODE_STR_SIZE + 2];
                    ff_timecode_set_smpte(&d,&h,&m,&s,&f,rate,word,prevent,skip);
                    printf("decode %08x %d/%d %u%u %u,%u,%u,%u,%u",word,rate.num,rate.den,
                           prevent,skip,d,h,m,s,f);
                    memset(b, 0xa5, sizeof(b)); buffer("smpte",b,av_timecode_make_smpte_tc_string2(b,rate,word,prevent,skip));
                    if (!r && !skip) {
                        memset(b, 0xa5, sizeof(b)); buffer("fixed",b,av_timecode_make_smpte_tc_string(b,word,prevent));
                        memset(b, 0xa5, sizeof(b)); buffer("mpeg",b,av_timecode_make_mpeg_tc_string(b,word));
                    }
                    putchar('\n');
                }
        }
    }
    const int rates_drop[] = { -90,-30,-1,0,24,25,30,60,90,120,150,300,3000 };
    for (unsigned i = 0; i < sizeof(rates_drop)/sizeof(*rates_drop); ++i)
        for (unsigned j = 0; j < sizeof(counts)/sizeof(*counts); ++j)
            printf("adjust %d %d %d\n", counts[j],rates_drop[i],
                   av_timecode_adjust_ntsc_framenum2(counts[j],rates_drop[i]));
    return 0;
}
