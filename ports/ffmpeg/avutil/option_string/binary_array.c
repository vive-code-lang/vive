/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/opt.h"
#include "libavutil/mem.h"

typedef struct Bytes {
    uint8_t *data;
    int size;
} Bytes;

typedef struct State {
    const AVClass *class;
    Bytes *values;
    unsigned count;
    char *label;
} State;

static const AVOption options[] = {
    { .name = "blobs", .type = AV_OPT_TYPE_BINARY | AV_OPT_TYPE_FLAG_ARRAY, .offset = offsetof(State, values) },
    { .name = "label", .type = AV_OPT_TYPE_STRING, .offset = offsetof(State, label) },
    { 0 }
};
static const AVClass class = { .class_name = "binary-options", .item_name = av_default_item_name,
                               .option = options, .version = LIBAVUTIL_VERSION_INT };

static void verify(const State *state, unsigned i, const char *expected, int n)
{
    assert(i < state->count && state->values[i].size == n);
    assert(!memcmp(state->values[i].data, expected, n));
}

static void parse(int legacy)
{
    State state = { .class = &class };
    const char input[] = "blobs=41:label=done";
    Bytes bytes = { (uint8_t *)input, sizeof(input) };
    assert(av_opt_set_array(&state, "blobs", 0, 0, 1, AV_OPT_TYPE_BINARY, &bytes) == 0);
    const char *owned = (const char *)state.values[0].data;
    int count = legacy ? av_set_options_string(&state, owned, "=", ":")
                       : av_opt_set_from_string(&state, owned, NULL, "=", ":");
    assert(count == 2 && state.count == 1 && !strcmp(state.label, "done"));
    verify(&state, 0, "A", 1);

    char separators[384];
    memset(separators, '#', sizeof(separators) - 2);
    strcpy(separators + sizeof(separators) - 2, "=");
    av_max_alloc(64);
    count = legacy ? av_set_options_string(&state, "blobs=42:label=ok", separators, ":")
                   : av_opt_set_from_string(&state, "blobs=42:label=ok", NULL, separators, ":");
    av_max_alloc(INT_MAX);
    assert(count == 2 && !strcmp(state.label, "ok"));
    verify(&state, 0, "B", 1);
    av_opt_free(&state);
}

int main(int argc, char **argv)
{
    State src = { .class = &class }, dst = { .class = &class };
    Bytes got[3] = { 0 };
    Bytes input = { (uint8_t *)"O\0K", 3 };

    assert(av_opt_set(&src, "blobs", "4142,430044", 0) == 0);
    verify(&src, 0, "AB", 2);
    verify(&src, 1, "C\0D", 3);
    assert(av_opt_set_array(&src, "blobs", 0, 1, 1, AV_OPT_TYPE_BINARY, &input) == 0);
    assert(src.count == 3);
    verify(&src, 1, "O\0K", 3);
    assert(av_opt_get_array(&src, "blobs", 0, 0, 3, AV_OPT_TYPE_BINARY, got) == 0);
    for (unsigned i = 0; i < src.count; i++) {
        assert(got[i].size == src.values[i].size && got[i].data != src.values[i].data);
        assert(!memcmp(got[i].data, src.values[i].data, got[i].size));
        av_free(got[i].data);
    }
    assert(av_opt_copy(&dst, &src) == 0 && dst.count == 3);
    verify(&dst, 0, "AB", 2);
    verify(&dst, 1, "O\0K", 3);
    verify(&dst, 2, "C\0D", 3);
    assert(av_opt_set(&src, "blobs", "no", 0) < 0 && src.count == 3);
    verify(&src, 1, "O\0K", 3);
    assert(av_opt_set(&src, "blobs", "", 0) == 0 && src.count == 0);
    av_opt_free(&src);
    av_opt_free(&dst);
    puts("binary arrays: set, insert, get, deep copy, refusal and clear");
    if (argc == 2 && !strcmp(argv[1], "parser")) {
        parse(0);
        parse(1);
        puts("binary array parser: owned source and disjoint separators passed");
    }
    return 0;
}
