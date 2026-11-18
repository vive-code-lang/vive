/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define HAVE_AV_CONFIG_H 1
#include <stdint.h>
#include <stdio.h>
#define ff_hls_muxer hls_append_test_muxer
#include "libavformat/hlsenc.c"

int main(void)
{
    const char * const patterns[] = { "", "%%", "%", "seg%05d.ts", "a%05x-%03d-%%d",
                                      "%v/%v-%d%d%7v", "%v%%%v", "%00000005d%05" };
    const char * const paths[] = { "foo", "/abc", "a/b/cc", "A/B/file", "a\\b\\cc", "a/b\\cc", "/Abc/foo" };
    av_log_set_level(AV_LOG_QUIET);
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(patterns); i++)
        for (int num = 0; num < 6; num++) {
            char *result = NULL;
            int n = replace_int_data_in_filename(&result, patterns[i], 'd', (int64_t)(num-3)*54321);
            if (n < 0 || !result)
                return 1;
            printf("n %d %s\n", n, result);
            av_free(result);
            n = replace_str_data_in_filename(&result, patterns[i], 'v', num & 1 ? "main" : "alt");
            if (n < 0 || !result)
                return 1;
            printf("s %d %s\n", n, result);
            av_free(result);
        }
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(paths); i++)
        for (unsigned j = 0; j < FF_ARRAY_ELEMS(paths); j++) {
            const char *p = get_relative_url(paths[i], paths[j]);
            printf("relative %d\n", p ? (int)(p - paths[j]) : -1);
        }
    return 0;
}
