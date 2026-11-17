/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define INPUT_FORMAT "nistsphere"
#include "../pcm/format/input_client.c"
#include "libavformat/internal.h"

int nist_test_ff_alloc_extradata(AVCodecParameters *par, int size)
{
    if (getenv("NIST_FAIL_EXTRA") && par->codec_id == AV_CODEC_ID_SHORTEN && size == 1) {
        fprintf(stderr, "Sphere Shorten extradata allocation failed\n");
        return AVERROR(ENOMEM);
    }
    return ff_alloc_extradata(par, size);
}

int av_dict_set(AVDictionary **, const char *, const char *, int);
int nist_test_av_dict_set(AVDictionary **dict, const char *key, const char *value, int flags)
{
    if (getenv("NIST_FAIL_TAG") && (flags & AV_DICT_APPEND) && !strcmp(key, "after")) {
        fprintf(stderr, "Sphere metadata append failed\n");
        return AVERROR(ENOMEM);
    }
    return av_dict_set(dict, key, value, flags);
}
