/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include "libavutil/mem.h"
#include "libavutil/tree.h"

enum { KEYS = 97 };
typedef struct Item { int key, id; } Item;
typedef struct Walk { int low, high, last, count; } Walk;
static int comparisons;

static int compare(const void *a, const void *b)
{
    const Item *x = a, *y = b;
    ++comparisons;
    return x->key < y->key ? INT_MIN : x->key > y->key ? INT_MAX : 0;
}

static int range(void *opaque, void *elem)
{
    Walk *w = opaque;
    int k = ((Item *)elem)->key;
    return k < w->low ? INT_MIN : k > w->high ? INT_MAX : 0;
}

static int visit(void *opaque, void *elem)
{
    Walk *w = opaque;
    int k = ((Item *)elem)->key;
    assert(w->last < k && k >= w->low && k <= w->high);
    w->last = k;
    ++w->count;
    return -1; /* AVTree visitors do not stop enumeration via their result. */
}

static void inspect(struct AVTreeNode *root, Item **present, int round)
{
    Item lo = { -2, -2 }, hi = { KEYS + 2, -3 };
    for (int k = -1; k <= KEYS; k++) {
        Item query = { k, -4 };
        void *neighbors[2] = { &lo, &hi };
        int l = k - 1, r = k + 1;
        while (l >= 0 && !present[l]) --l;
        while (r < KEYS && !present[r]) ++r;
        comparisons = 0;
        Item *value = av_tree_find(root, &query, compare, neighbors);
        assert(value == (k >= 0 && k < KEYS ? present[k] : NULL));
        assert(neighbors[0] == (l >= 0 ? present[l] : &lo));
        assert(neighbors[1] == (r < KEYS ? present[r] : &hi));
        printf("find %d %d %d %d %d %d\n", round, k, value ? value->id : -1,
               ((Item *)neighbors[0])->id, ((Item *)neighbors[1])->id, comparisons);
        assert(av_tree_find(root, &query, compare, NULL) == value);
    }
    Walk all = { 0, KEYS - 1, -1, 0 }, slice = { 27, 74, -1, 0 };
    av_tree_enumerate(root, &all, NULL, visit);
    av_tree_enumerate(root, &slice, range, visit);
    int count = 0, within = 0;
    for (int k = 0; k < KEYS; k++) {
        if (!present[k]) continue;
        count++;
        within += k >= slice.low && k <= slice.high;
    }
    assert(count == all.count && within == slice.count);
}

int main(void)
{
    Item data[2][KEYS], *present[KEYS] = { 0 };
    struct AVTreeNode *root = NULL;
    for (int k = 0; k < KEYS; k++) {
        data[0][k] = (Item){ k, 10 + k };
        data[1][k] = (Item){ k, 110 + k };
    }
    printf("node size %d\n", av_tree_node_size);
    inspect(root, present, -1);
    for (int round = 0; round < 9; round++) {
        for (int j = 0; j < KEYS; j++) {
            int k = round == 0 ? j : round == 8 ? KEYS - j - 1 : (j * 43 + round * 13) % KEYS;
            int removing = round == 8 || (round && (k + round * 5) % 7 < 3);
            Item *key = &data[round & 1][k], *before = present[k];
            struct AVTreeNode *supplied = removing ? NULL : av_tree_node_alloc();
            struct AVTreeNode *spare = supplied;
            assert(removing || supplied);
            comparisons = 0;
            Item *ret = av_tree_insert(&root, key, compare, &spare);
            if (removing) {
                assert((spare != NULL) == (before != NULL));
                present[k] = NULL;
            } else if (before) {
                assert(ret == before && spare == supplied);
            } else {
                assert(!spare);
                present[k] = key;
            }
            printf("edit %d %d %d %d %d %d\n", j, removing, k, ret ? ret->id : -1, !!spare, comparisons);
            av_free(spare);
        }
        inspect(root, present, round);
    }
    assert(!root);
    for (int k = 0; k < KEYS; k++) {
        struct AVTreeNode *node = av_tree_node_alloc();
        av_tree_insert(&root, &data[0][(k * 31) % KEYS], compare, &node);
        assert(!node);
    }
    av_tree_destroy(root);
    return 0;
}
