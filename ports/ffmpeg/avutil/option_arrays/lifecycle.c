/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/channel_layout.h"
#include "libavutil/dict.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"

typedef struct Context {
    const AVClass *class;
    char **words;
    unsigned nb_words;
    int *numbers;
    unsigned nb_numbers;
    char *label;
    AVDictionary *dictionary;
    AVChannelLayout layout;
} Context;

#define ARRAY(id, member, kind, limits, minimum, maximum) \
    { .name = id, .offset = offsetof(Context, member), .type = AV_OPT_TYPE_##kind | AV_OPT_TYPE_FLAG_ARRAY, \
      .default_val.arr = limits, .min = minimum, .max = maximum }

static const AVOptionArrayDef word_limits = { .size_min = 1, .size_max = 5, .sep = '|' };
static const AVOption opts[] = {
    ARRAY("words", words, STRING, &word_limits, 0, 0),
    ARRAY("numbers", numbers, INT, NULL, -12, 12),
    { .name = "label", .type = AV_OPT_TYPE_STRING, .offset = offsetof(Context, label) },
    { .name = "dict", .type = AV_OPT_TYPE_DICT, .offset = offsetof(Context, dictionary) },
    { .name = "layout", .type = AV_OPT_TYPE_CHLAYOUT, .offset = offsetof(Context, layout) },
    { 0 }
};
static const AVClass class = { .class_name = "arrays", .item_name = av_default_item_name,
                               .option = opts, .version = LIBAVUTIL_VERSION_INT };

static void words(Context *ctx, const char *text)
{
    uint8_t *result = NULL;
    assert(av_opt_get(ctx, "words", 0, &result) == 0);
    assert(!strcmp((char *)result, text));
    av_free(result);
}

static void alter(void)
{
    Context ctx = { .class = &class }, dst = { .class = &class };
    unsigned n = 99;
    char *got[2] = { 0 };
    const char *replacement[] = { "B", "C" };
    int initial[] = { -2, 4, 6 }, invalid[] = { 3, 19 };
    int64_t wide[3] = { 0 };
    double fraction = 2.0, real[2] = { 0 };
    AVRational ratio[2] = { 0 };

    assert(av_opt_get_array_size(&ctx, "label", 0, &n) == AVERROR(EINVAL) && n == 99);
    assert(av_opt_get_array_size(&ctx, "absent", 0, &n) == AVERROR_OPTION_NOT_FOUND && n == 99);
    assert(av_opt_set(&ctx, "words", "a\\|b|c\\\\d|", 0) == 0);
    words(&ctx, "a\\|b|c\\\\d");
    assert(av_opt_set_array(&ctx, "words", 0, 1, 2, AV_OPT_TYPE_STRING, ctx.words) == 0);
    words(&ctx, "a\\|b|a\\|b|c\\\\d|c\\\\d");
    assert(av_opt_set_array(&ctx, "words", AV_OPT_ARRAY_REPLACE, 3, 2, AV_OPT_TYPE_STRING, replacement) == 0);
    assert(av_opt_set_array(&ctx, "words", 0, 5, 1, AV_OPT_TYPE_STRING, replacement) == AVERROR(EINVAL));
    assert(av_opt_set_array(&ctx, "words", 0, 1, 2, AV_OPT_TYPE_FLAG_ARRAY | AV_OPT_TYPE_STRING, NULL) == AVERROR(EINVAL));
    assert(av_opt_set_array(&ctx, "words", 0, 1, 2, AV_OPT_TYPE_STRING, NULL) == 0);
    words(&ctx, "a\\|b|B|C");
    assert(av_opt_set_array(&ctx, "words", 0, 0, 3, AV_OPT_TYPE_STRING, NULL) == AVERROR(EINVAL));
    assert(av_opt_get_array(&ctx, "words", 0, 1, 2, AV_OPT_TYPE_STRING, got) == 0);
    assert(!strcmp(got[0], "B") && !strcmp(got[1], "C") && got[0] != ctx.words[1]);
    av_free(got[0]); av_free(got[1]);

    assert(av_opt_set_array(&ctx, "numbers", 0, 0, 3, AV_OPT_TYPE_INT, initial) == 0);
    assert(av_opt_set_array(&ctx, "numbers", AV_OPT_ARRAY_REPLACE, 1, 2, AV_OPT_TYPE_INT, invalid) == AVERROR(ERANGE));
    assert(av_opt_get_array(&ctx, "numbers", 0, 0, 3, AV_OPT_TYPE_INT64, wide) == 0);
    assert(wide[0] == -2 && wide[1] == 4 && wide[2] == 6);
    assert(av_opt_set_array(&ctx, "numbers", AV_OPT_ARRAY_REPLACE, 1, 1, AV_OPT_TYPE_DOUBLE, &fraction) == 0);
    assert(av_opt_get_array(&ctx, "numbers", 0, 0, 2, AV_OPT_TYPE_RATIONAL, ratio) == 0);
    assert(ratio[0].num == -2 && ratio[0].den == 1 && ratio[1].num == 2 && ratio[1].den == 1);
    assert(av_opt_get_array(&ctx, "numbers", 0, 1, 2, AV_OPT_TYPE_DOUBLE, real) == 0);
    assert(real[0] == 2 && real[1] == 6);
    assert(av_opt_get_array(&ctx, "numbers", 0, 2, 2, AV_OPT_TYPE_DOUBLE, real) == AVERROR(EINVAL));
    assert(av_opt_get_array(&ctx, "numbers", 0, 0, 1, AV_OPT_TYPE_COLOR, real) == AVERROR(ENOSYS));
    assert(av_opt_set_array(&ctx, "numbers", AV_OPT_ARRAY_REPLACE, 1, UINT_MAX, AV_OPT_TYPE_INT, initial) == AVERROR(EINVAL));

    assert(av_opt_set(&ctx, "label", "owner", 0) == 0);
    assert(av_dict_set(&ctx.dictionary, "k", "v", 0) == 0);
    dst = ctx;
    assert(av_opt_copy(&dst, &ctx) == 0);
    assert(dst.words != ctx.words && dst.words[0] != ctx.words[0] && dst.label != ctx.label);
    assert(dst.dictionary != ctx.dictionary && dst.numbers != ctx.numbers);
    av_opt_free(&ctx);
    words(&dst, "a\\|b|B|C");
    assert(!strcmp(av_dict_get(dst.dictionary, "k", NULL, 0)->value, "v"));
    assert(av_opt_set(&dst, "words", "", 0) == AVERROR(EINVAL) && !dst.words && !dst.nb_words);
    av_opt_free(&dst);
    av_opt_free(&dst);
}

static void ownership(void)
{
    Context ctx = { .class = &class }, dst;
    assert(av_opt_set(&ctx, "words", "left|middle|right", 0) == 0);
    assert(av_channel_layout_custom_init(&ctx.layout, 2) == 0);
    ctx.layout.u.map[0].id = AV_CHAN_FRONT_RIGHT;
    ctx.layout.u.map[1].id = AV_CHAN_FRONT_LEFT;
    dst = ctx;
    assert(av_opt_copy(&dst, &ctx) == 0);
    assert(dst.layout.u.map != ctx.layout.u.map && ctx.layout.u.map[0].id == AV_CHAN_FRONT_RIGHT);
    assert(av_opt_copy(&ctx, &ctx) == 0 && ctx.layout.u.map[1].id == AV_CHAN_FRONT_LEFT);
    words(&ctx, "left|middle|right");
    av_opt_free(&dst);

    av_max_alloc(1);
    assert(av_opt_set_array(&ctx, "words", 0, 1, 1, AV_OPT_TYPE_STRING, NULL) == AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    words(&ctx, "left|middle|right");

    dst = ctx;
    av_max_alloc(1);
    assert(av_opt_copy(&dst, &ctx) == AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    assert(!dst.words && !dst.nb_words && !dst.layout.u.map);
    av_opt_free(&dst);
    assert(ctx.layout.u.map[0].id == AV_CHAN_FRONT_RIGHT);
    words(&ctx, "left|middle|right");

    /* The first element copies; the second string exceeds the allocator limit. */
    char large[100];
    memset(large, 'x', sizeof(large) - 1);
    large[sizeof(large) - 1] = 0;
    const char *values[] = { "short", large };
    assert(av_opt_set_array(&ctx, "words", AV_OPT_ARRAY_REPLACE, 0, 2, AV_OPT_TYPE_STRING, values) == 0);
    char *output[2] = { 0 };
    dst = ctx;
    av_max_alloc(48);
    assert(av_opt_get_array(&ctx, "words", 0, 0, 2, AV_OPT_TYPE_STRING, output) == AVERROR(ENOMEM));
    assert(!output[0] && !output[1]);
    assert(av_opt_set_array(&ctx, "words", 0, 1, 2, AV_OPT_TYPE_STRING, values) == AVERROR(ENOMEM));
    assert(av_opt_copy(&dst, &ctx) == AVERROR(ENOMEM));
    av_max_alloc(INT_MAX);
    assert(!dst.words && !dst.nb_words);
    av_opt_free(&dst);
    assert(ctx.nb_words == 3 && !strcmp(ctx.words[0], "short") && !strcmp(ctx.words[1], large));
    av_opt_free(&ctx);
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    alter();
    if (argc > 1 && !strcmp(argv[1], "ownership"))
        ownership();
    puts("AVOption array mutations, numeric conversions and copy lifetime passed");
    return 0;
}
