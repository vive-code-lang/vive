/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_cbs_content.h>

typedef struct ViveCBSContent {
    CodedBitstreamContext *ctx;
    CodedBitstreamUnit *unit;
    CodedBitstreamUnitTypeDescriptor *desc;
    void *copy, *previous;
} ViveCBSContent;

static ViveCBSContent *content_job(uint64_t handle)
{
    return (ViveCBSContent *)(uintptr_t)handle;
}

bool CBS_CONTENT_CANDIDATE(uint64_t handle, uint64_t index, uint64_t wanted,
                           uint64_t *arity, uint64_t *matches)
{
    ViveCBSContent *j = content_job(handle);
    if (!j->ctx->codec->unit_types) {
        *arity = *matches = 0;
        return true;
    }
    j->desc = &j->ctx->codec->unit_types[index];
    *arity = (int64_t)j->desc->nb_unit_types;
    return VIVE_CBS_ROOT(content_matches)((const uint8_t *)&j->desc->unit_type,
                                         sizeof(j->desc->unit_type), *arity,
                                         wanted, HAVE_BIGENDIAN, matches);
}

bool CBS_CONTENT_SHAPE(uint64_t handle, uint64_t *complex, uint64_t *cloneable,
                       uint64_t *offsets)
{
    CodedBitstreamUnitTypeDescriptor *d = content_job(handle)->desc;
    av_assert0(d->content_type == CBS_CONTENT_TYPE_INTERNAL_REFS ||
               d->content_type == CBS_CONTENT_TYPE_COMPLEX);
    *complex = d->content_type == CBS_CONTENT_TYPE_COMPLEX;
    *cloneable = *complex && d->type.complex.content_clone;
    *offsets = *complex ? 0 : d->type.ref.nb_offsets;
    return true;
}

bool CBS_CONTENT_EXCLUSIVE(uint64_t handle)
{
    return av_refstruct_exclusive(content_job(handle)->previous);
}

static void content_free(AVRefStructOpaque opaque, void *object)
{
    ViveCBSContent j = { .desc = opaque.c, .copy = object };
    VIVE_CBS_ROOT(content_release)((uintptr_t)&j, j.desc->type.ref.nb_offsets);
}

bool CBS_CONTENT_ALLOCATE(uint64_t handle, uint64_t complex)
{
    ViveCBSContent *j = content_job(handle);
    j->copy = av_refstruct_alloc_ext_c(j->desc->content_size, 0,
              (AVRefStructOpaque){ .c = j->desc },
              complex ? j->desc->type.complex.content_free : content_free);
    return j->copy != NULL;
}

bool CBS_CONTENT_COPY(uint64_t handle)
{
    ViveCBSContent *j = content_job(handle);
    memcpy(j->copy, j->unit->content, j->desc->content_size);
    return true;
}

/* A descriptor names the data pointer. Its owner immediately follows it. */
static uint8_t *content_field(ViveCBSContent *j, void *object, uint64_t field)
{
    return (uint8_t *)object + j->desc->type.ref.offsets[field];
}

static AVBufferRef **content_ref(ViveCBSContent *j, void *object, uint64_t field)
{
    return (AVBufferRef **)(content_field(j, object, field) + sizeof(void *));
}

bool CBS_CONTENT_CLEAR_REF(uint64_t handle, uint64_t field)
{
    ViveCBSContent *j = content_job(handle);
    *content_ref(j, j->copy, field) = NULL;
    return true;
}

bool CBS_CONTENT_SOURCE_REF(uint64_t handle, uint64_t field, uint64_t *present, uint64_t *owned)
{
    ViveCBSContent *j = content_job(handle);
    void *data;
    memcpy(&data, content_field(j, j->unit->content, field), sizeof(data));
    *present = data != NULL;
    *owned = *content_ref(j, j->unit->content, field) != NULL;
    av_assert0(*present || !*owned);
    return true;
}

bool CBS_CONTENT_RETAIN_REF(uint64_t handle, uint64_t field)
{
    ViveCBSContent *j = content_job(handle);
    AVBufferRef **ref = content_ref(j, j->copy, field);
    *ref = av_buffer_ref(*content_ref(j, j->unit->content, field));
    return *ref != NULL;
}

bool CBS_CONTENT_RELEASE_REF(uint64_t handle, uint64_t field)
{
    ViveCBSContent *j = content_job(handle);
    av_buffer_unref(content_ref(j, j->copy, field));
    return true;
}

bool CBS_CONTENT_ROLLBACK(uint64_t handle)
{
    av_refstruct_unref(&content_job(handle)->copy);
    return true;
}

bool CBS_CONTENT_CUSTOM_CLONE(uint64_t handle, uint64_t *status)
{
    ViveCBSContent *j = content_job(handle);
    *status = j->desc->type.complex.content_clone(&j->copy, j->unit);
    return true;
}

bool CBS_CONTENT_PUBLISH(uint64_t handle)
{
    ViveCBSContent *j = content_job(handle);
    j->unit->content = j->unit->content_ref = j->copy;
    return true;
}

bool CBS_CONTENT_RELEASE_PREVIOUS(uint64_t handle)
{
    av_refstruct_unref(&content_job(handle)->previous);
    return true;
}

enum { CBS_CONTENT_NEW, CBS_CONTENT_SHARED, CBS_CONTENT_WRITABLE };

static int content_acquire(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit, int operation)
{
    ViveCBSContent j = { .ctx = ctx, .unit = unit, .previous = unit->content_ref };
    uint64_t status;
    if (!VIVE_CBS_ROOT(content_acquire)((uintptr_t)&j, unit->type, operation, !!j.previous,
                                      AVERROR(ENOSYS), AVERROR(ENOMEM), AVERROR(EINVAL),
                                      AVERROR_PATCHWELCOME, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

int CBS_FUNC(alloc_unit_content)(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    av_assert0(!unit->content && !unit->content_ref);
    return content_acquire(ctx, unit, CBS_CONTENT_NEW);
}

int CBS_FUNC(make_unit_refcounted)(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    av_assert0(unit->content);
    return content_acquire(ctx, unit, CBS_CONTENT_SHARED);
}

int CBS_FUNC(make_unit_writable)(CodedBitstreamContext *ctx, CodedBitstreamUnit *unit)
{
    av_assert0(unit->content);
    return content_acquire(ctx, unit, CBS_CONTENT_WRITABLE);
}
