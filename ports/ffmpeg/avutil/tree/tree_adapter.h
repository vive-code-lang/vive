/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_avtree.h>
#include "libavutil/avassert.h"

typedef struct TreeCallbacks {
    int (*compare)(const void *, const void *);
    int (*range)(void *, void *);
    int (*visit)(void *, void *);
    void *opaque;
} TreeCallbacks;

bool ff_vive_tree_child(uint64_t ref, uint64_t side, uint64_t *out)
{
    *out = (uintptr_t)((const AVTreeNode *)(uintptr_t)ref)->child[side];
    return true;
}

bool ff_vive_tree_element(uint64_t ref, uint64_t *out)
{
    *out = (uintptr_t)((const AVTreeNode *)(uintptr_t)ref)->elem;
    return true;
}

bool ff_vive_tree_balance(uint64_t ref, uint64_t *out)
{
    *out = ((const AVTreeNode *)(uintptr_t)ref)->state;
    return true;
}

bool ff_vive_tree_set_child(uint64_t ref, uint64_t side, uint64_t value)
{
    ((AVTreeNode *)(uintptr_t)ref)->child[side] = (AVTreeNode *)(uintptr_t)value;
    return true;
}

bool ff_vive_tree_set_element(uint64_t ref, uint64_t value)
{
    ((AVTreeNode *)(uintptr_t)ref)->elem = (void *)(uintptr_t)value;
    return true;
}

bool ff_vive_tree_set_balance(uint64_t ref, uint64_t value)
{
    ((AVTreeNode *)(uintptr_t)ref)->state = (int)value;
    return true;
}

bool ff_vive_tree_compare(uint64_t ref, uint64_t a, uint64_t b, uint64_t *order)
{
    const TreeCallbacks *calls = (const TreeCallbacks *)(uintptr_t)ref;
    *order = calls->compare((const void *)(uintptr_t)a, (const void *)(uintptr_t)b);
    return true;
}

bool ff_vive_tree_range(uint64_t ref, uint64_t value, uint64_t *order)
{
    const TreeCallbacks *calls = (const TreeCallbacks *)(uintptr_t)ref;
    *order = calls->range ? calls->range(calls->opaque, (void *)(uintptr_t)value) : 0;
    return true;
}

bool ff_vive_tree_visit(uint64_t ref, uint64_t value)
{
    const TreeCallbacks *calls = (const TreeCallbacks *)(uintptr_t)ref;
    calls->visit(calls->opaque, (void *)(uintptr_t)value);
    return true;
}

bool ff_vive_tree_release(uint64_t node)
{
    av_free((AVTreeNode *)(uintptr_t)node);
    return true;
}

void *av_tree_find(const AVTreeNode *root, void *key, int (*cmp)(const void *, const void *), void *next[2])
{
    TreeCallbacks call = { .compare = cmp };
    uint64_t found, before, after, touched;
    av_assert0(vive_av_tree_find_value((uintptr_t)&call, (uintptr_t)root, (uintptr_t)key, next != NULL,
                                       &found, &before, &after, &touched));
    if (touched & 1) next[0] = (void *)(uintptr_t)before;
    if (touched & 2) next[1] = (void *)(uintptr_t)after;
    return (void *)(uintptr_t)found;
}

void *av_tree_insert(AVTreeNode **root, void *key, int (*cmp)(const void *, const void *), AVTreeNode **next)
{
    TreeCallbacks call = { .compare = cmp };
    uint64_t result, head, spare;
    av_assert0(vive_av_tree_change((uintptr_t)&call, (uintptr_t)*root, (uintptr_t)key, (uintptr_t)*next,
                                   &result, &head, &spare));
    *root = (AVTreeNode *)(uintptr_t)head;
    *next = (AVTreeNode *)(uintptr_t)spare;
    return (void *)(uintptr_t)result;
}

void av_tree_destroy(AVTreeNode *root)
{
    av_assert0(vive_av_tree_free((uintptr_t)root));
}

void av_tree_enumerate(AVTreeNode *root, void *opaque, int (*cmp)(void *, void *), int (*visit)(void *, void *))
{
    TreeCallbacks call = { .range = cmp, .visit = visit, .opaque = opaque };
    av_assert0(vive_av_tree_walk((uintptr_t)&call, (uintptr_t)root));
}
