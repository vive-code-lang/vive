/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Run against either implementation of the pinned public FFmpeg ABI. */
#include <limits.h>
#include <locale.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <wchar.h>
#include "libavutil/bprint.h"
#include "libavutil/mem.h"

static void bytes(const void *ptr, size_t n)
{
    const unsigned char *p = ptr;
    for (size_t i = 0; i < n; i++)
        printf("%02x", p[i]);
}

static void state(const char *label, const AVBPrint *b)
{
    unsigned used = b->len < b->size ? b->len + 1 : b->size;
    printf("%s len=%u size=%u max=%u inline=%d bytes=", label, b->len,
           b->size, b->size_max, b->str == b->reserved_internal_buffer);
    bytes(b->str, used);
    putchar('\n');
}

static void append_v(AVBPrint *b, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    av_vbprintf(b, fmt, ap);
    va_end(ap);
}

static void reserve(AVBPrint *b, unsigned want)
{
    unsigned char *ptr = NULL;
    unsigned size = 0;
    av_bprint_get_buffer(b, want, &ptr, &size);
    printf("reserve %u actual=%u offset=%td\n", want, size,
           ptr ? (char *)ptr - b->str : (ptrdiff_t)-1);
    state("reserved", b);
}

static void finish(AVBPrint *b, int take)
{
    char *result = NULL;
    int ret = av_bprint_finalize(b, take ? &result : NULL);
    printf("final %d status=%d len=%u size=%u detached=%d result=%d ",
           take, ret, b->len, b->size, !b->str, !!result);
    if (result)
        bytes(result, b->size);
    putchar('\n');
    av_free(result);
}

static void histories(unsigned initial, unsigned maximum, int take)
{
    AVBPrint b;
    av_bprint_init(&b, initial, maximum);
    printf("initial=%u max=%u take=%d\n", initial, maximum, take);
    state("fresh", &b);
    reserve(&b, b.size);
    av_bprint_append_data(&b, "r\0s", 3);
    state("binary", &b);
    reserve(&b, b.size + 1);
    append_v(&b, "/%*s/%d", 7, "xy", -73);
    state("va_list", &b);
    av_bprintf(&b, "%s", "");
    av_bprintf(&b, "%lc", (wint_t)0xd800);
    state("empty-or-failed-format", &b);
    av_bprint_chars(&b, 'X', 1031);
    state("after-growth", &b);
    av_bprint_clear(&b);
    state("cleared", &b);
    av_bprintf(&b, "%02048d", -9);
    state("format-growth", &b);
    finish(&b, take);
}

static void external(unsigned cap)
{
    unsigned char arena[96];
    AVBPrint b;
    memset(arena, 0xa5, sizeof(arena));
    av_bprint_init_for_buffer(&b, (char *)arena + 7, cap);
    av_bprint_append_data(&b, "AB\0cd", 5);
    if (cap >= 11)
        av_bprint_append_data(&b, b.str, 5);
    av_bprint_escape(&b, "<\042'&&>", NULL, AV_ESCAPE_MODE_XML, 12);
    state("external", &b);
    av_bprint_chars(&b, '!', UINT_MAX);
    av_bprint_chars(&b, '?', 88);
    state("saturated", &b);
    av_bprint_clear(&b);
    av_bprintf(&b, "%c%s", 'p', "q");
    printf("external-cap=%u canaries-and-payload=", cap);
    bytes(arena, sizeof(arena));
    putchar('\n');
}

static void escapes(void)
{
    const char *const inputs[] = {"", " \t<&>\042 'x' \\ \r",
                                  "\v\f!\tM\377\n", "\n", "ordinary", NULL};
    const char *const special[] = {NULL, "", "\t!<x\377"};
    const int modes[] = {AV_ESCAPE_MODE_AUTO, AV_ESCAPE_MODE_BACKSLASH,
                         AV_ESCAPE_MODE_QUOTE, AV_ESCAPE_MODE_XML, 71};
    for (unsigned i = 0; inputs[i]; i++)
        for (unsigned m = 0; m < sizeof(modes) / sizeof(modes[0]); m++)
            for (int flags = 0; flags < 16; flags++)
                for (unsigned s = 0; s < sizeof(special) / sizeof(special[0]); s++) {
                    AVBPrint b;
                    char *result = NULL;
                    int len = av_escape(&result, inputs[i], special[s], modes[m], flags);
                    printf("escape input=%u mode=%d flags=%d chars=%u returned=%d ",
                           i, modes[m], flags, s, len);
                    if (result)
                        bytes(result, strlen(result) + 1);
                    putchar('\n');
                    av_free(result);
                    av_bprint_init(&b, 0, 12);
                    av_bprint_chars(&b, '=', 3);
                    av_bprint_escape(&b, inputs[i], special[s], modes[m], flags);
                    state("append-escape", &b);
                }
}

static void live_aliases(void)
{
    AVBPrint b;
    char arena[64];
    const int modes[] = {AV_ESCAPE_MODE_BACKSLASH, AV_ESCAPE_MODE_QUOTE,
                         AV_ESCAPE_MODE_XML};
    for (unsigned i = 0; i < sizeof(modes) / sizeof(modes[0]); i++) {
        memset(arena, 0xac, sizeof(arena));
        av_bprint_init_for_buffer(&b, arena + 8, 40);
        av_bprint_append_data(&b, "<a'\\x", 5);
        av_bprint_escape(&b, b.str, NULL, modes[i], AV_ESCAPE_FLAG_XML_SINGLE_QUOTES);
        state("live-source", &b);
        printf("live-source-backing ");
        bytes(arena, sizeof(arena));
        putchar('\n');
        av_bprint_init_for_buffer(&b, arena + 8, 40);
        memcpy(b.str + 1, "<'\\x", 5);
        av_bprint_escape(&b, b.str + 1, NULL, modes[i], AV_ESCAPE_FLAG_XML_SINGLE_QUOTES);
        state("source-in-spare-storage", &b);
    }
    av_bprint_init_for_buffer(&b, arena + 8, 40);
    av_bprint_append_data(&b, "q", 1);
    av_bprint_escape(&b, "xxyyx", b.str, AV_ESCAPE_MODE_BACKSLASH, AV_ESCAPE_FLAG_STRICT);
    state("live-specials", &b);
    /* The inline array remains live after growth moves the destination to the
     * heap. Formatting a partial XML entity can overwrite the source NUL in
     * that array before the allocator runs. */
    av_bprint_init(&b, 0, UINT_MAX);
    av_bprint_chars(&b, 'i', b.size - 2);
    b.str[b.len - 1] = '&';
    av_bprint_escape(&b, b.str + b.len - 1, NULL, AV_ESCAPE_MODE_XML, 0);
    state("live-source-across-inline-growth", &b);
    finish(&b, 0);
    av_bprint_init(&b, 0, AV_BPRINT_SIZE_AUTOMATIC);
    av_bprint_chars(&b, 'a', 255);
    av_bprint_escape(&b, (const char *)&b.len, NULL, AV_ESCAPE_MODE_BACKSLASH, 0);
    state("live-public-length", &b);
    finish(&b, 0);
}

static void calendar(void)
{
    char large[2060];
    const struct tm date = { .tm_year = 124, .tm_mon = 1, .tm_mday = 29,
                             .tm_hour = 15, .tm_min = 12, .tm_sec = 41, .tm_isdst = -1 };
    memset(large, 'a', sizeof(large) - 1);
    large[sizeof(large) - 1] = 0;
    const char *const formats[] = {"", "%Y/%m/%d %H:%M:%S", "%Z", large};
    const unsigned limits[] = {0, 4, 24, 1030, UINT_MAX};
    for (unsigned i = 0; i < sizeof(limits) / sizeof(limits[0]); i++)
        for (unsigned j = 0; j < sizeof(formats) / sizeof(formats[0]); j++) {
            AVBPrint b;
            av_bprint_init(&b, 0, limits[i]);
            av_bprint_chars(&b, '#', 1);
            av_bprint_strftime(&b, formats[j], &date);
            printf("time format=%u max=%u ", j, limits[i]);
            state("date", &b);
            finish(&b, 0);
        }
}

static void allocation_failures(void)
{
    AVBPrint b;
    char text[1120], marker, *output;
    memset(text, 'x', sizeof(text) - 1);
    text[sizeof(text) - 1] = 0;
    av_max_alloc(6);
    av_bprint_init(&b, 1100, UINT_MAX);
    av_bprint_append_data(&b, text, sizeof(text) - 1);
    state("growth-refused", &b);
    finish(&b, 1);
    for (unsigned trim = 0; trim < 2; trim++) {
        output = &marker;
        const char *src = trim ? text + sizeof(text) - 12 : text;
        int ret = av_escape(&output, src, NULL, AV_ESCAPE_MODE_QUOTE, 0);
        printf("escape-refused %u status=%d untouched=%d null=%d\n",
               trim, ret, output == &marker, !output);
    }
    av_max_alloc(INT_MAX);
    av_bprint_init(&b, 0, UINT_MAX);
    av_max_alloc(6);
    av_bprint_append_data(&b, text, sizeof(text) - 1);
    av_max_alloc(INT_MAX);
    reserve(&b, 42);
    av_bprint_chars(&b, '!', 3);
    state("still-truncated", &b);
    av_bprint_clear(&b);
    av_bprint_append_data(&b, text, sizeof(text) - 1);
    state("growth-after-clear", &b);
    finish(&b, 0);
    av_bprint_init(&b, 2048, UINT_MAX);
    av_bprint_chars(&b, 'h', 10);
    av_max_alloc(6);
    finish(&b, 1);
    av_max_alloc(INT_MAX);
}

static void count_only(void)
{
    AVBPrint b;
    av_bprint_init(&b, 0, AV_BPRINT_SIZE_COUNT_ONLY);
    av_bprint_append_data(&b, NULL, UINT_MAX - 9);
    state("count-null-source", &b);
    av_bprint_append_data(&b, NULL, 17);
    state("count-saturated", &b);
}

int main(void)
{
    setlocale(LC_ALL, "C");
    const unsigned limits[] = {0, 1, 2, 17, sizeof(AVBPrint) - offsetof(AVBPrint, reserved_internal_buffer),
                               1100, UINT_MAX};
    for (unsigned i = 0; i < sizeof(limits) / sizeof(limits[0]); i++) {
        histories(0, limits[i], 0);
        histories(1500, limits[i], 1);
    }
    const unsigned sizes[] = {0, 1, 2, 5, 11, 24, 80};
    for (unsigned i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++)
        external(sizes[i]);
    for (int take = 0; take < 2; take++) {
        AVBPrint b;
        av_bprint_init_for_buffer(&b, av_malloc(32), 32);
        av_bprint_chars(&b, 'e', 5);
        finish(&b, take);
    }
    escapes();
    live_aliases();
    calendar();
    allocation_failures();
    count_only();
    return 0;
}
