/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/internal.h"
#include "libavformat/urldecode.h"
#include "libavutil/opt.h"

typedef struct QueryOptions {
    const AVClass *class;
    int enabled, listen, n;
    char *text;
} QueryOptions;

static const AVOption options[] = {
    { "enabled", "", offsetof(QueryOptions, enabled), AV_OPT_TYPE_BOOL, { .i64 = 0 }, 0, 1, 0 },
    { "listen", "", offsetof(QueryOptions, listen), AV_OPT_TYPE_INT, { .i64 = 0 }, 0, 2, 0 },
    { "n", "", offsetof(QueryOptions, n), AV_OPT_TYPE_INT, { .i64 = 0 }, -7, 23, 0 },
    { "text", "", offsetof(QueryOptions, text), AV_OPT_TYPE_STRING, { .str = NULL }, 0, 0, 0 },
    { NULL }
};

static const AVClass query_class = { .class_name = "query", .item_name = av_default_item_name,
                                     .version = LIBAVUTIL_VERSION_INT, .option = options };

static void show_log(void *object, int level, const char *fmt, va_list ap)
{
    printf("log %d ", level);
    vprintf(fmt, ap);
}

static void hex(const uint8_t *data, size_t size)
{
    for (size_t i = 0; i < size; ++i) printf("%02x", data[i]);
}

static void percent_cases(void)
{
    static const char *const inputs[] = { "", "%", "%+", "a++%20b", "%2b%00tail", "%AF+%ad", "%Z+%4g%",
                                         "%++++", "abc%41xyz", "%41%42%4", "%ff%gg!" };
    const int offsets[] = { 0, 13, 16, 17, 19, 31 };
    const int rooms[] = { 0, 2, 7, 15, 33 };
    printf("null %d\n", ff_urldecode(NULL, 0) == NULL);
    for (size_t i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {
        const size_t length = strlen(inputs[i]);
        const size_t limits[] = { 0, 1, length ? length - 1 : 0, length, length + 1 };
        for (int plus = 0; plus <= 1; ++plus) {
            char *out = ff_urldecode(inputs[i], plus);
            printf("alloc %zu %d ", i, plus);
            hex((const uint8_t *)out, strlen(out));
            puts("");
            av_free(out);
            for (size_t j = 0; j < sizeof(offsets) / sizeof(offsets[0]); ++j)
                for (size_t k = 0; k < sizeof(rooms) / sizeof(rooms[0]); ++k)
                    for (size_t m = 0; m < sizeof(limits) / sizeof(limits[0]); ++m) {
                        uint8_t storage[80];
                        memset(storage, 0xa5, sizeof(storage));
                        memcpy(storage + 16, inputs[i], length + 1);
                        int result = ff_urldecode_len((char *)storage + offsets[j], rooms[k],
                                                      (const char *)storage + 16, limits[m], plus);
                        printf("part %zu %d %d %d %zu %d ", i, plus, offsets[j], rooms[k], limits[m], result);
                        hex(storage, sizeof(storage));
                        puts("");
                    }
        }
    }
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        percent_cases();
        return 0;
    }
    av_log_set_callback(show_log);
    av_log_set_level(AV_LOG_TRACE);
    for (int i = 1; i < argc; ++i) {
        for (int allow = 0; allow <= 1; ++allow) {
            QueryOptions q = { .class = &query_class };
            av_opt_set_defaults(&q);
            int status = ff_parse_opts_from_query_string(&q, argv[i], allow);
            printf("query %d %d %d %d %d %d ", i, allow, status, q.enabled, q.listen, q.n);
            if (q.text) hex((const uint8_t *)q.text, strlen(q.text));
            else putchar('-');
            putchar('\n');
            av_opt_free(&q);
        }
    }
    return 0;
}
