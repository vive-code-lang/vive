/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_fragment.h>

typedef struct FFViveCBSFragment {
    CodedBitstreamFragment *frag;
    CodedBitstreamUnit *grown;
    CodedBitstreamUnitType type;
    void *content, *content_ref;
    uint8_t *bytes;
    size_t size;
    AVBufferRef *input, *pending;
    CodedBitstreamContext *ctx;
    enum AVDiscard skip;
} FFViveCBSFragment;

static FFViveCBSFragment *cbf_job(uint64_t handle)
{
    return (FFViveCBSFragment *)(uintptr_t)handle;
}

bool CBF_ALLOCATE(uint64_t h, uint64_t count)
{
    FFViveCBSFragment *j = cbf_job(h);
    j->grown = av_malloc_array(count, sizeof(*j->grown));
    return j->grown != NULL;
}

bool CBF_COPY(uint64_t h, uint64_t to, uint64_t from, uint64_t count)
{
    FFViveCBSFragment *j = cbf_job(h);
    memcpy(j->grown + to, j->frag->units + from, count * sizeof(*j->grown));
    return true;
}

bool CBF_INSTALL(uint64_t h, uint64_t capacity)
{
    FFViveCBSFragment *j = cbf_job(h);
    av_free(j->frag->units);
    j->frag->units = j->grown;
    j->frag->nb_units_allocated = capacity;
    return true;
}

bool CBF_SHIFT(uint64_t h, uint64_t to, uint64_t from, uint64_t count)
{
    CodedBitstreamUnit *units = cbf_job(h)->frag->units;
    memmove(units + to, units + from, count * sizeof(*units));
    return true;
}

bool CBF_INITIALIZE(uint64_t h, uint64_t index)
{
    CodedBitstreamUnit *unit = &cbf_job(h)->frag->units[index];
    *unit = (CodedBitstreamUnit){ 0 };
    return true;
}

bool CBF_COUNT(uint64_t h, uint64_t count)
{
    cbf_job(h)->frag->nb_units = count;
    return true;
}

bool CBF_BORROW_DATA(uint64_t h)
{
    FFViveCBSFragment *j = cbf_job(h);
    j->pending = av_buffer_ref(j->input);
    return j->pending != NULL;
}

bool CBF_OWN_DATA(uint64_t h)
{
    FFViveCBSFragment *j = cbf_job(h);
    j->pending = av_buffer_create(j->bytes, j->size, NULL, NULL, 0);
    return j->pending != NULL;
}

bool CBF_FREE_BYTES(uint64_t h)
{
    av_free(cbf_job(h)->bytes);
    return true;
}

bool CBF_DROP_PENDING(uint64_t h)
{
    av_buffer_unref(&cbf_job(h)->pending);
    return true;
}

bool CBF_KEEP_CONTENT(uint64_t h)
{
    FFViveCBSFragment *j = cbf_job(h);
    j->content_ref = av_refstruct_ref(j->content_ref);
    return true;
}

bool CBF_STORE_CONTENT(uint64_t h, uint64_t index)
{
    FFViveCBSFragment *j = cbf_job(h);
    CodedBitstreamUnit *unit = &j->frag->units[index];
    unit->type = j->type;
    unit->content = j->content;
    unit->content_ref = j->content_ref;
    return true;
}

bool CBF_STORE_DATA(uint64_t h, uint64_t index)
{
    FFViveCBSFragment *j = cbf_job(h);
    CodedBitstreamUnit *unit = &j->frag->units[index];
    unit->type = j->type;
    unit->data = j->bytes;
    unit->data_size = j->size;
    unit->data_ref = j->pending;
    return true;
}

bool CBF_RELEASE_ROW(uint64_t h, uint64_t index)
{
    CodedBitstreamUnit *unit = &cbf_job(h)->frag->units[index];
    av_refstruct_unref(&unit->content_ref);
    unit->content = NULL;
    av_buffer_unref(&unit->data_ref);
    unit->data = NULL;
    unit->data_size = unit->data_bit_padding = 0;
    return true;
}

bool CBF_RELEASE_DATA(uint64_t h)
{
    CodedBitstreamFragment *frag = cbf_job(h)->frag;
    av_buffer_unref(&frag->data_ref);
    frag->data = NULL;
    frag->data_size = frag->data_bit_padding = 0;
    return true;
}

bool CBF_RELEASE_ARRAY(uint64_t h)
{
    CodedBitstreamFragment *frag = cbf_job(h)->frag;
    av_freep(&frag->units);
    frag->nb_units_allocated = 0;
    return true;
}

bool CBF_DISCARDED(uint64_t h, uint64_t index, uint64_t *discard)
{
    FFViveCBSFragment *j = cbf_job(h);
    *discard = j->ctx->codec->discarded_unit(j->ctx, &j->frag->units[index], j->skip) != 0;
    return true;
}

static int cbf_insert(FFViveCBSFragment *j, int position, int is_data, int has_reference)
{
    uint64_t at, suffix, request;
    av_assert0(position == -1 || (position >= 0 && position <= j->frag->nb_units));
    VIVE_CBS_ROOT(frag_plan)((int64_t)position, j->frag->nb_units, j->frag->nb_units_allocated,
                             &at, &suffix, &request);
    return VIVE_CBS_ROOT(frag_insert)((uintptr_t)j, at, suffix, request, is_data, has_reference)
           ? 0 : AVERROR(ENOMEM);
}

int CBS_FUNC(insert_unit_content)(CodedBitstreamFragment *frag, int position, CodedBitstreamUnitType type,
                                 void *content, void *content_ref)
{
    FFViveCBSFragment j = { .frag = frag, .type = type, .content = content, .content_ref = content_ref };
    return cbf_insert(&j, position, 0, !!content_ref);
}

int CBS_FUNC(append_unit_data)(CodedBitstreamFragment *frag, CodedBitstreamUnitType type,
                              uint8_t *data, size_t size, AVBufferRef *buf)
{
    FFViveCBSFragment j = { .frag = frag, .type = type, .bytes = data, .size = size, .input = buf };
    return cbf_insert(&j, frag->nb_units, 1, !!buf);
}

void CBS_FUNC(delete_unit)(CodedBitstreamFragment *frag, int position)
{
    FFViveCBSFragment j = { .frag = frag };
    av_assert0(0 <= position && position < frag->nb_units);
    VIVE_CBS_ROOT(frag_delete)((uintptr_t)&j, position, frag->nb_units);
}

void CBS_FUNC(fragment_reset)(CodedBitstreamFragment *frag)
{
    FFViveCBSFragment j = { .frag = frag };
    VIVE_CBS_ROOT(frag_reset)((uintptr_t)&j, frag->nb_units, 0);
}

av_cold void CBS_FUNC(fragment_free)(CodedBitstreamFragment *frag)
{
    FFViveCBSFragment j = { .frag = frag };
    VIVE_CBS_ROOT(frag_reset)((uintptr_t)&j, frag->nb_units, 1);
}

void CBS_FUNC(discard_units)(CodedBitstreamContext *ctx, CodedBitstreamFragment *frag,
                            enum AVDiscard skip, int flags)
{
    FFViveCBSFragment j = { .frag = frag, .ctx = ctx, .skip = skip };
    VIVE_CBS_ROOT(frag_discard)((uintptr_t)&j, frag->nb_units, !!ctx->codec->discarded_unit,
                                !!(flags & DISCARD_FLAG_KEEP_NON_VCL));
}
