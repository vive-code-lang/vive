/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "tx_plan_vive.h"

bool ff_vive_tx_child_array(uint64_t node, uint64_t *base)
{
    *base = (uintptr_t)((AVTXContext *)(uintptr_t)node)->sub;
    return true;
}

bool ff_vive_tx_uninitialize(uint64_t node)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)node;
    if (s->cd_self && s->cd_self->uninit) s->cd_self->uninit(s);
    return true;
}

bool ff_vive_tx_release_storage(uint64_t node, uint64_t free_children)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)node;
    if (free_children) av_freep(&s->sub);
    av_freep(&s->map);
    av_freep(&s->exp);
    av_freep(&s->tmp);
    s->nb_sub = 0;
    s->opaque = NULL;
    memset(s->fn, 0, sizeof(s->fn));
    return true;
}
