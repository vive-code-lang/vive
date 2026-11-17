/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavcodec/codec_desc.h"
#include "libavformat/avformat_internal.h"
#include "libavformat/internal.h"

#ifdef FORMAT_IO_SEEDED
void format_io_seed(const char *previous);
#endif

static void log_text(void *opaque, int level, const char *format, va_list args)
{
    if (level <= AV_LOG_ERROR) {
        fputs("log ", stdout);
        vprintf(format, args);
    }
}

static void codec_cases(void)
{
    const AVCodecDescriptor *d = NULL;
    while ((d = avcodec_descriptor_next(d)))
        printf("codec %d %d\n", d->id, ff_is_intra_only(d->id));
    const int unknown[] = {0, -1, INT_MAX, 0x7fff};
    for (int i = 0; i < FF_ARRAY_ELEMS(unknown); i++)
        printf("unknown %d %d\n", unknown[i], ff_is_intra_only(unknown[i]));
}

static void list_cases(void)
{
    /* Increasing allocation sizes separate failures after 0, 1, 2 or 3
     * successful strdup calls without interposing the allocator. */
    char *strings[] = { "a", "bb", "ccc", "dddd" };
    for (int mask = 0; mask < 16; ++mask) {
        AVFormatContext src = {
            .codec_whitelist = mask & 1 ? strings[0] : NULL,
            .format_whitelist = mask & 2 ? strings[1] : NULL,
            .protocol_whitelist = mask & 4 ? strings[2] : NULL,
            .protocol_blacklist = mask & 8 ? strings[3] : NULL,
        };
        for (int limit = 1; limit <= 6; ++limit) {
            AVFormatContext dst = { 0 };
            av_max_alloc(limit);
            int ret = ff_copy_whiteblacklists(&dst, &src);
            av_max_alloc(SIZE_MAX);
            char *copied[] = { dst.codec_whitelist, dst.format_whitelist,
                               dst.protocol_whitelist, dst.protocol_blacklist };
            printf("list %x %d ret=%d", mask, limit, ret);
            for (int i = 0; i < 4; i++) {
                printf(" %s:%d", copied[i] ? copied[i] : "-", copied[i] && copied[i] != strings[i]);
                av_free(copied[i]);
            }
            putchar('\n');
        }
    }
}

static void url_case(const char *label, const char *url, const char *allow,
                     const char *deny, int fail)
{
    AVFormatContext s = { .protocol_whitelist = (char *)allow, .protocol_blacklist = (char *)deny };
    char *owned = av_strdup("before");
    ff_format_set_url(&s, owned);
    uintptr_t previous = (uintptr_t)s.url;
    if (fail) av_max_alloc(1);
    int ret = ff_format_check_set_url(&s, url);
    av_max_alloc(SIZE_MAX);
    printf("url %s ret=%d same=%d text=%s\n", label, ret, previous == (uintptr_t)s.url, s.url);
    av_free(s.url);
}

static void url_cases(void)
{
    char borrowed[] = "https://user@host.example/path";
    AVFormatContext s = { 0 };
    char *owned = av_strdup("owned");
    ff_format_set_url(&s, owned);
    printf("set transferred=%d\n", s.url == owned);
    const int ret = ff_format_check_set_url(&s, borrowed);
    borrowed[0] = 'X';
    printf("borrow ret=%d distinct=%d text=%s\n", ret, s.url != borrowed, s.url);
    uintptr_t previous = (uintptr_t)s.url;
    const int alias_ret = ff_format_check_set_url(&s, s.url);
    printf("alias ret=%d changed=%d text=%s\n", alias_ret, previous != (uintptr_t)s.url, s.url);
    av_free(s.url);

    static const char *urls[] = {
        "https://user:pass@[::1]:42/p?q#f", "HELLO://host", "https://[bad/path",
        "file,cache:/track", "proto+1:key", "s:p?x", ":/empty", "x://[::1]oops",
        "s:embedded\0other:fake", "s:///absolute", "s://[v6]:port", "../bare", "", "//host:4/foo"
    };
    static const char *list[] = { NULL, "", "file,https", "s", "cache", "HELLO", "hello", ",s,",
                                  "https,http", "proto+1", "s:s" };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(urls); ++i) {
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(list); ++j) {
            /* Bare paths have no defined protocol bytes in the original
             * when a list consults the old stack buffer. Tested separately. */
            if (i >= 11 && j) continue;
            char label[80];
            snprintf(label, sizeof(label), "%u-allow-%u", i, j);
            url_case(label, urls[i], list[j], NULL, 0);
            snprintf(label, sizeof(label), "%u-deny-%u", i, j);
            url_case(label, urls[i], NULL, list[j], 0);
        }
    }
    url_case("allow_then_deny", "https:x", "http,https", "https", 0);
    url_case("allow_first", "https:x", "file", "https", 0);
    url_case("allocation", "https:x", "https", "file", 1);

    for (int n = 62; n <= 65; n++) {
        char url[100], allowed[70], prefix[64];
        memset(allowed, 'a', n);
        allowed[n] = 0;
        snprintf(url, sizeof(url), "%s:payload", allowed);
        memset(prefix, 'a', 63);
        prefix[63] = 0;
        url_case("long-full", url, allowed, NULL, 0);
        url_case("long-prefix", url, prefix, NULL, 0);
    }
}

typedef struct {
    AVIOContext *expected;
    AVIOContext **slot;
    AVIOContext *replacement;
    int status;
    int called;
} Closing;

static int close_callback(AVFormatContext *s, AVIOContext *pb)
{
    Closing *c = s->opaque;
    printf("callback same=%d slot=%d\n", c->expected == pb, *c->slot == pb);
    ++c->called;
    *c->slot = c->replacement;
    return c->status;
}

static void close_cases(void)
{
    AVIOContext original = { 0 }, replacement = { 0 };
    const int statuses[] = {0, 17, AVERROR(EIO)};
    for (int present = 0; present < 2; ++present) {
        for (int i = 0; i < FF_ARRAY_ELEMS(statuses); ++i) {
            AVFormatContext s = { .io_close2 = close_callback, .pb = present ? &original : NULL };
            Closing c = { &original, &s.pb, &replacement, statuses[i], 0 };
            s.opaque = &c;
            int result = ff_format_io_close(&s, &s.pb);
            printf("close %d %d ret=%d calls=%d clear=%d\n", present, i, result, c.called, !s.pb);
        }
    }
}

int main(int argc, char **argv)
{
    av_log_set_callback(log_text);
    if (argc == 2) {
#ifdef FORMAT_IO_SEEDED
        format_io_seed(argv[1]);
#endif
        url_case("bare-with-allow", "clips/example", "tcp", NULL, 0);
        url_case("bare-with-deny", "clips/example", NULL, "tcp", 0);
        return 0;
    }
    codec_cases();
    list_cases();
    url_cases();
    close_cases();
    return 0;
}
