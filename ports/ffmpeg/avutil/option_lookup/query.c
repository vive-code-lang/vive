/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/opt.h"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct Node {
    const AVClass *class;
    struct Node *children[2];
    int number, flags, *values;
    unsigned count;
} Node;

#define N(field) offsetof(Node, field)
#define E AV_OPT_FLAG_ENCODING_PARAM
#define D AV_OPT_FLAG_DECODING_PARAM
static const AVOptionArrayDef array = {0};
static const AVOption root_opts[] = {
    {"shared", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 2}, 0, 10, E | D},
    {"root", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 2}, 0, 10, E | D},
    {"bits", NULL, N(flags), AV_OPT_TYPE_FLAGS, {.i64 = 4}, 0, 255, E, "features"},
    {"on", NULL, 0, AV_OPT_TYPE_CONST, {.i64 = 4}, 0, 255, E, "features"},
    {"on", NULL, 0, AV_OPT_TYPE_CONST, {.i64 = 32}, 0, 255, D, "other"},
    {"array", NULL, N(values), AV_OPT_TYPE_INT | AV_OPT_TYPE_FLAG_ARRAY, {.arr = &array}, 0, 10, E},
    {NULL}
};
static const AVOption branch_opts[] = {
    {"shared", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 5}, 0, 10, D},
    {"branch", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 5}, 0, 10, D}, {NULL}
};
static const AVOption leaf_opts[] = {
    {"shared", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 7}, 0, 10, E},
    {"leaf", NULL, N(number), AV_OPT_TYPE_INT, {.i64 = 7}, 0, 10, E}, {NULL}
};
static unsigned real_calls, class_calls;
static const AVClass root_cls, branch_cls, leaf_cls;
static void *live_child(void *object, void *prev)
{
    Node *node = object;
    real_calls++;
    if (!prev)
        return node->children[0];
    return prev == node->children[0] ? node->children[1] : NULL;
}
static const AVClass *root_child(void **cursor)
{
    uintptr_t pos = (uintptr_t)*cursor;
    *cursor = (void *)(pos + 1);
    class_calls++;
    return pos == 0 ? &branch_cls : pos == 1 ? &leaf_cls : NULL;
}
static const AVClass *branch_child(void **cursor)
{
    uintptr_t pos = (uintptr_t)*cursor;
    *cursor = (void *)(pos + 1);
    class_calls++;
    return pos == 0 ? &leaf_cls : NULL;
}
static const AVClass root_cls = {.class_name = "root", .option = root_opts,
    .version = LIBAVUTIL_VERSION_INT, .child_next = live_child, .child_class_iterate = root_child};
static const AVClass branch_cls = {.class_name = "branch", .option = branch_opts,
    .version = LIBAVUTIL_VERSION_INT, .child_next = live_child, .child_class_iterate = branch_child};
static const AVClass leaf_cls = {.class_name = "leaf", .option = leaf_opts,
    .version = LIBAVUTIL_VERSION_INT};

static int index_of(const AVOption *o)
{
    const AVOption *tables[] = {root_opts, branch_opts, leaf_opts};
    for (int i = 0; i < 3; i++)
        for (int j = 0; tables[i][j].name; j++)
            if (&tables[i][j] == o)
                return i * 100 + j;
    return o ? -2 : -1;
}

int main(void)
{
    Node a = {.class = &leaf_cls, .number = 7}, b = {.class = &leaf_cls, .number = 1};
    Node branch = {.class = &branch_cls, .children = {&a, NULL}, .number = 5};
    Node root = {.class = &root_cls, .children = {&branch, &b}, .number = 2, .flags = 4};
    Node *nodes[] = {&root, &branch, &a, &b};
    const char *keys[] = {"shared", "root", "leaf", "branch", "on", "bits", "array", "ROOT", ""};
    const char *units[] = {NULL, "features", "other", ""};
    const int masks[] = {0, E, D, E | D};
    for (int search = 0; search <= 3; search++) {
        const AVClass *fake = &root_cls;
        void *obj = search & AV_OPT_SEARCH_FAKE_OBJ ? (void *)&fake : (void *)&root;
        for (unsigned i = 0; i < sizeof(keys) / sizeof(*keys); i++)
            for (unsigned j = 0; j < sizeof(units) / sizeof(*units); j++)
                for (unsigned k = 0; k < sizeof(masks) / sizeof(*masks); k++) {
                    void *selected = &fake;
                    real_calls = class_calls = 0;
                    const AVOption *opt = av_opt_find2(obj, keys[i], units[j], masks[k], search, &selected);
                    int owner = selected == NULL ? -1 : selected == &fake ? -2 : -3;
                    for (int n = 0; n < 4; n++)
                        if (selected == nodes[n])
                            owner = n;
                    printf("%d %d %u %u\n", index_of(opt), owner, real_calls, class_calls);
                }
    }
    for (unsigned j = 0; j < sizeof(keys) / sizeof(*keys); j++) {
        int local = av_opt_is_set_to_default_by_name(&root, keys[j], 0);
        int deep = av_opt_is_set_to_default_by_name(&root, keys[j], AV_OPT_SEARCH_CHILDREN);
        int flag = av_opt_flag_is_set(&root, "bits", keys[j]);
#if FF_API_OPT_PTR
        char *at = av_opt_ptr(&root_cls, &root, keys[j]);
        printf("ptr %td ", at ? at - (char *)&root : -1);
#endif
        printf("default %d %d flag %d\n", local, deep, flag);
    }
    return 0;
}
