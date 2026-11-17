/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int denied_token, token_calls;
char *__real_av_get_token(const char **, const char *);
char *__wrap_av_get_token(const char **cursor, const char *terms)
{
    token_calls++;
    return token_calls == denied_token ? NULL : __real_av_get_token(cursor, terms);
}

static void text(const char *s)
{
    if (!s) {
        putchar('-');
        return;
    }
    for (; *s; s++)
        printf("%02x", (unsigned char)*s);
}

static void contents(const AVDictionary *m)
{
    const AVDictionaryEntry *e = NULL;
    printf(" %d", av_dict_count(m));
    while ((e = av_dict_iterate(m, e))) {
        putchar(' ');
        text(e->key);
        putchar('=');
        text(e->value);
    }
    putchar('\n');
}

static void parse_cases(void)
{
    static const char *const inputs[] = {
        NULL, "", "k=v", "A=x:a=y", "x:", "=x", "k=", "x=y:", "x=y::z=v", ":k=v", "one=first:second=",
        "one=first:bad", "a=1;b:2", "a='quoted:value':b=done", "'a=b'=p:q=r", "a=one\\:two:b=three",
        "  left =  right  ", "a=foo\\", "a='unfinished:x=y", "a=b\\=c:d=e", "a=>b|c>d", "a=b\t:c=\nq",
        "a=b::a=c", "a=b:a=b", "a=b:c=d:e=f"
    };
    const char *ks[] = {"=", "=:", ">", "", "=|"}, *ps[] = {":", ";", "|", ":", ""};
    for (unsigned preset = 0; preset < 2; preset++) {
        for (unsigned flags = 0; flags < 256; flags++) {
            for (unsigned i = 0; i < sizeof(inputs) / sizeof(*inputs); i++) {
                for (unsigned sep = 0; sep < 5; sep++) {
                    AVDictionary *m = NULL;
                    if (preset)
                        assert(!av_dict_set(&m, "a", "seed", 0));
                    int result = av_dict_parse_string(&m, inputs[i], ks[sep], ps[sep], flags);
                    printf("parse %u %u %u %u %d", preset, flags, i, sep, result);
                    contents(m);
                    av_dict_free(&m);
                }
            }
        }
    }
}

static void render(unsigned mode, unsigned i, unsigned j, unsigned key_sep, unsigned pair_sep)
{
    AVDictionary *m = NULL;
    if (mode) {
        assert(!av_dict_set(&m, "a =:b", "quo'\\ te\n", 0));
        assert(!av_dict_set(&m, "name", "\xff;\x80", AV_DICT_MULTIKEY));
        assert(!av_dict_set(&m, "name", "", AV_DICT_MULTIKEY));
    }
    if (mode == 2) {
        char wide[2100];
        memset(wide, '%', sizeof(wide) - 1);
        wide[sizeof(wide) - 1] = 0;
        assert(!av_dict_set(&m, "long", wide, 0));
    }
    char *unchanged = (char *)(uintptr_t)1, *out = unchanged;
    int result = av_dict_get_string(m, &out, key_sep, pair_sep);
    printf("print %u %u %u %d %d ", mode, i, j, result, out == unchanged);
    if (out != unchanged) {
        text(out);
        av_free(out);
    }
    putchar('\n');
    assert(av_dict_get_string(m, NULL, key_sep, pair_sep) < 0);
    av_dict_free(&m);
}

static void integers(void)
{
    static const int64_t edges[] = {
        INT64_MIN, INT64_MIN + 1, INT32_MIN, -10, -1, 0, 1, 9, 10, INT32_MAX, INT64_MAX - 1, INT64_MAX
    };
    uint64_t state = 0xe10005a5f454a017ULL;
    for (int i = 0; i < 16384; i++) {
        state = state * 6364136223846793005ULL + 1;
        int64_t number = i < (int)(sizeof(edges) / sizeof(*edges)) ? edges[i] : (int64_t)state;
        int flags = (i & 3) * 4;
        AVDictionary *m = NULL;
        char *key = flags & AV_DICT_DONT_STRDUP_KEY ? av_strdup("integer") : "integer";
        assert(!av_dict_set_int(&m, key, number, flags));
        const AVDictionaryEntry *e = av_dict_get(m, "integer", NULL, 0);
        char expected[22];
        snprintf(expected, sizeof(expected), "%" PRId64, number);
        assert(e && !strcmp(e->value, expected));
        printf("int %" PRId64 " %d %s\n", number, flags, e->value);
        av_dict_free(&m);
    }
}

static void failures(void)
{
    for (int cap = 0; cap <= 7; cap++) {
        AVDictionary *m = NULL;
        assert(!av_dict_set(&m, "pre", "old", 0));
        token_calls = 0;
        denied_token = cap;
        int result = av_dict_parse_string(&m, "one=1:two=2:three=3", "=", ":", 0);
        denied_token = 0;
        printf("parse-failure %d %d", cap, result);
        contents(m);
        av_dict_free(&m);
    }
    for (int populated = 0; populated <= 1; populated++) {
        AVDictionary *m = NULL;
        if (populated)
            assert(!av_dict_set(&m, "x", "y", 0));
        char *unchanged = (char *)(uintptr_t)1, *out = unchanged;
        av_max_alloc(0);
        int result = av_dict_get_string(m, &out, '=', ':');
        av_max_alloc(INT_MAX);
        printf("print-failure %d %d %d\n", populated, result, out == NULL);
        if (out != unchanged)
            av_free(out);
        av_dict_free(&m);
    }
}

int main(void)
{
    const unsigned char seps[] = {0, '=', ':', ';', '\\', '\'', ' ', '!', 0xff, 0x80};
    parse_cases();
    for (unsigned mode = 0; mode < 3; mode++)
        for (unsigned i = 0; i < sizeof(seps); i++)
            for (unsigned j = 0; j < sizeof(seps); j++)
                render(mode, i, j, seps[i], seps[j]);
    integers();
    failures();
    return 0;
}
