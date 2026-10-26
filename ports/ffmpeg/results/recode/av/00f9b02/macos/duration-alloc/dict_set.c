/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavutil/dict.h>
#include <libavutil/error.h>

int vive_test_dict_set(AVDictionary **dst, const char *key, const char *value, int flags)
{
    static unsigned ordinal; /* These calls run on the encoder thread. */
    if (strcmp(key, "DURATION") || flags != AV_DICT_DONT_OVERWRITE ||
        av_dict_get(*dst, key, NULL, 0))
        return av_dict_set(dst, key, value, flags);

    const char *fail = getenv("VIVE_TEST_DURATION_COPY");
    ++ordinal;
    int rc = fail && strtoul(fail, NULL, 10) == ordinal ? AVERROR(ENOMEM) :
             av_dict_set(dst, key, value, flags);
    fprintf(stderr, "DURATION_COPY %u %s %d\n", ordinal, value, rc);
    return rc;
}
