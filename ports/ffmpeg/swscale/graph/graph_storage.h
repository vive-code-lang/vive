/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_sws_graph_clone_list(uint64_t list, uint64_t capacity, uint64_t *out)
{
    const SwsOpList *src = (const void *)(uintptr_t)list;
    SwsOpList *copy = av_memdup(src, sizeof(*src));
    if (copy) {
        copy->ops = src->ops ? av_malloc_array(capacity, sizeof(*src->ops)) : NULL;
        if (copy->ops) memcpy(copy->ops, src->ops, src->num_ops * sizeof(*src->ops));
        else av_freep(&copy);
    }
    *out = (uintptr_t)copy;
    return true;
}

bool ff_vive_sws_graph_retain_matrix(uint64_t list, uint64_t i)
{
    const SwsOpList *s = (const void *)(uintptr_t)list;
    av_refstruct_ref(s->ops[i].dither.matrix);
    return true;
}

bool ff_vive_sws_graph_release_item(uint64_t list, uint64_t i)
{
    op_uninit(&((SwsOpList *)(uintptr_t)list)->ops[i]);
    return true;
}

bool ff_vive_sws_graph_move_items(uint64_t list, uint64_t from, uint64_t to, uint64_t count)
{
    SwsOpList *s = (void *)(uintptr_t)list;
    if (count) memmove(&s->ops[to], &s->ops[from], count * sizeof(*s->ops));
    return true;
}

bool ff_vive_sws_graph_set_count(uint64_t list, uint64_t n)
{
    ((SwsOpList *)(uintptr_t)list)->num_ops = n;
    return true;
}

bool ff_vive_sws_graph_grow_items(uint64_t list, uint64_t capacity, uint64_t *got)
{
    SwsOpList *s = (void *)(uintptr_t)list;
    SwsOp *items = av_realloc_array(s->ops, capacity, sizeof(*items));
    if (items) s->ops = items;
    *got = items != NULL;
    return true;
}

bool ff_vive_sws_graph_place_item(uint64_t list, uint64_t at, uint64_t item)
{
    SwsOpList *s = (void *)(uintptr_t)list;
    s->ops[at] = *(const SwsOp *)(uintptr_t)item;
    return true;
}

bool ff_vive_sws_graph_discard_item(uint64_t item)
{
    op_uninit((void *)(uintptr_t)item);
    return true;
}

bool ff_vive_sws_graph_free_storage(uint64_t list)
{
    SwsOpList *s = (void *)(uintptr_t)list;
    av_free(s->ops); av_free(s);
    return true;
}
