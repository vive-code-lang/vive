/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <inttypes.h>
#include <locale.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "libavutil/parseutils.h"
#include "libavutil/log.h"

static void logs(void *ctx, int level, const char *fmt, va_list args)
{
    (void)ctx;
    printf("log %d ", level);
    vprintf(fmt, args);
}

static void color(const char *s, int n)
{
    uint8_t pixel[] = { 0xcd, 0xed, 0x1a, 0xff, 0xb1 };
    int ret = av_parse_color(pixel, s, n, NULL);
    printf("color %s %d %d %02x%02x%02x%02x %02x\n", s, n, ret, pixel[0], pixel[1], pixel[2], pixel[3], pixel[4]);
}

#if defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>

static int color_window(const char *s)
{
    size_t page = (size_t)sysconf(_SC_PAGESIZE), n = strlen(s);
    char *map = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || mprotect(map + page, page, PROT_NONE))
        return 2;
    char *span = map + page - n;
    memcpy(span, s, n);  /* The API length is the only terminator. */
    uint8_t dst[4] = { 1, 2, 3, 4 };
    av_log_set_callback(logs);
    int code = av_parse_color(dst, span, (int)n, NULL);
    printf("window %d %02x%02x%02x%02x\n", code, dst[0], dst[1], dst[2], dst[3]);
    munmap(map, 2 * page);
    return 0;
}
#endif

static void dump_bytes(const unsigned char *data, size_t count)
{
    for (size_t i = 0; i < count; ++i)
        printf("%02x", data[i]);
    putchar('\n');
}

static void tags(const char *input)
{
    unsigned char output[64];
    const int capacities[] = { -3, 0, 1, 3, 16, (int)sizeof(output) };
    const char *keys[] = { "", "x", "test", "q", "k", "missing" };
    for (unsigned i = 0; i < sizeof(capacities) / sizeof(*capacities); ++i) {
        for (unsigned j = 0; j < sizeof(keys) / sizeof(*keys); ++j) {
            memset(output, 0xA3, sizeof(output));
            int ret = av_find_info_tag((char *)output, capacities[i], keys[j], input);
            printf("tag %s %s %d %d ", input, keys[j], capacities[i], ret);
            dump_bytes(output, sizeof(output));
        }
    }
}

static void ratios(const char *input)
{
    const int bounds[] = { 1, 7, 1001000, 2147483647 };
    AVRational q;
    for (unsigned i = 0; i < sizeof(bounds) / sizeof(*bounds); ++i) {
        q = (AVRational){ -101, 202 };
        int ret = av_parse_ratio(&q, input, bounds[i], 0, NULL);
        printf("ratio %d %s %d %d %d\n", bounds[i], input, ret, q.num, q.den);
    }
    q = (AVRational){ -101, 202 };
    int ret = av_parse_video_rate(&q, input);
    printf("rate %s %d %d %d\n", input, ret, q.num, q.den);
}

static void palette(void)
{
    for (int i = 0; ; ++i) {
        const uint8_t *rgb = (const void *)(uintptr_t)1;
        const char *name = av_get_known_color_name(i, &rgb);
        if (!name) {
            printf("end %d %d\n", i, rgb == (const void *)(uintptr_t)1);
            return;
        }
        printf("known %d %s %02x%02x%02x\n", i, name, rgb[0], rgb[1], rgb[2]);
        color(name, -1);
        char key[72];
        size_t j;
        for (j = 0; name[j]; ++j) {
            char c = name[j];
            if (!(j & 1) && c >= 'A' && c <= 'Z') c += 'a' - 'A';
            key[j] = c;
        }
        strcpy(key + j, "@0.375");
        color(key, -1);
    }
}

int main(int argc, char **argv)
{
#if defined(__unix__) || defined(__APPLE__)
    if (argc == 2) return color_window(argv[1]);
#endif
    av_log_set_callback(logs);
    setlocale(LC_ALL, "");
    char line[4096];
    while (fgets(line, sizeof(line), stdin)) {
        line[strcspn(line, "\n")] = 0;
        const char *input = line + 2;
        switch (line[0]) {
        case 'r': ratios(input); break;
        case 's': {
            int w = -17, h = 39;
            int ret = av_parse_video_size(&w, &h, input);
            printf("size %s %d %d %d\n", input, ret, w, h);
            break;
        }
        case 'c': {
            int len = (int)strlen(input);
            color(input, -1);
            color(input, len);
            if (len > 3) color(input, len - 2);
            break;
        }
        case 't':
            for (int duration = 0; duration <= 1; ++duration) {
                int64_t ts = 75;
                int rc = av_parse_time(&ts, input, duration);
                printf("time %d %s %d %"PRId64"\n", duration, input, rc, ts);
            }
            break;
        case 'f': tags(input); break;
        }
    }
    palette();
    /* Earlier writes can replace the current separator or a later key. */
    for (unsigned d = 0; d <= 14; ++d) {
        char both[64] = "?first=abc&x=x+y&last=z";
        int yes = av_find_info_tag(both + d, 8, "x", both);
        printf("alias %u %d ", d, yes);
        dump_bytes((const unsigned char *)both, 28);
    }
    return ferror(stdin) || ferror(stdout);
}
