/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/dict.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned fold(unsigned a) {return 'A' <= a && a <= 'Z' ? a + 32 : a;}

int main(int argc, char **argv)
{
    AVDictionary *dict = NULL;
    unsigned calls = 0, hits = 0;
    assert(!av_dict_count(NULL) && !av_dict_iterate(NULL, NULL) && !av_dict_get(NULL, "x", NULL, 0));
    for (unsigned stored = 1; stored < 256; stored++) {
        char name[] = {stored, 'x', 0};
        assert(!av_dict_set(&dict, name, "first", AV_DICT_MULTIKEY));
        assert(!av_dict_set(&dict, name, "second", AV_DICT_MULTIKEY));
        assert(av_dict_count(dict) == 2);
        const AVDictionaryEntry *first = av_dict_iterate(dict, NULL), *second = av_dict_iterate(dict, first);
        assert(first && second && !av_dict_iterate(dict, second) && !av_dict_get(dict, NULL, first, 0));
        for (unsigned wanted = 0; wanted < 256; wanted++) for (unsigned n = 0; n <= 3; n++) {
            char key[] = {wanted, 'X', '!', 0};
            key[n] = 0;
            for (int flags = 0; flags < 4; flags++) {
                size_t length = strlen(key);
                int case_sensitive = flags & AV_DICT_MATCH_CASE;
                int match = length < 3 && (length == 2 || (flags & AV_DICT_IGNORE_SUFFIX));
                if (length)
                    match &= case_sensitive ? wanted == stored : fold(wanted) == fold(stored);
                if (length > 1)
                    match &= !case_sensitive;
                assert(av_dict_get(dict, key, NULL, flags) == (match ? first : NULL));
                assert(av_dict_get(dict, key, first, flags) == (match ? second : NULL));
                assert(!av_dict_get(dict, key, second, flags));
                calls += 3;
                hits += 2 * match;
            }
        }
        av_dict_free(&dict);
    }
    if (argc > 1 && !strcmp(argv[1], "checked-cursors")) {
        assert(!av_dict_set(&dict, "first", "v", 0));
        const AVDictionaryEntry *first = av_dict_iterate(dict, NULL);
        AVDictionaryEntry unrelated = {0};
        assert(!av_dict_iterate(dict, &unrelated) && !av_dict_get(dict, "first", &unrelated, 0));
        const void *bad = (const char *)first + 1;
        assert(!av_dict_iterate(dict, bad) && !av_dict_get(dict, "first", bad, 0));
        assert(!av_dict_iterate(dict, first + 1));
        av_dict_free(&dict);
    }
    printf("%u lookups %u returned entries\n", calls, hits);
    return 0;
}
