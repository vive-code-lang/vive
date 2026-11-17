/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef FORMAT_INSTANCE
#include "libavformat/cbs.h"
#endif
#include "libavcodec/cbs_internal.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#ifdef CHECKED_CONTENT
#include <vive_cbs_content.h>
#endif

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d: %s\n", __LINE__, #x); exit(1); } } while (0)

typedef struct Record {
    int marker;
    struct { void *data; AVBufferRef *ref; } field[2];
} Record;

static int refuse_ref, ref_calls, clones, custom_result, frees, last_descriptor;
static void custom_free(AVRefStructOpaque opaque, void *object);
static int custom_clone(void **copy, CodedBitstreamUnit *unit);

static CodedBitstreamUnitTypeDescriptor descriptors[] = {
    { .nb_unit_types = 3, .unit_type.list = {12, 6, 14}, .content_size = sizeof(Record),
      .content_type = CBS_CONTENT_TYPE_INTERNAL_REFS,
      .type.ref = {2, {offsetof(Record, field[0]), offsetof(Record, field[1])}} },
    { .nb_unit_types = CBS_UNIT_TYPE_RANGE, .unit_type.range = {6, 21}, .content_size = sizeof(Record),
      .content_type = CBS_CONTENT_TYPE_COMPLEX, .type.complex = {custom_free, custom_clone} },
    { .nb_unit_types = 2, .unit_type.list = {0, 51}, .content_size = sizeof(Record),
      .content_type = CBS_CONTENT_TYPE_COMPLEX, .type.complex = {custom_free, NULL} },
    { .nb_unit_types = CBS_UNIT_TYPE_RANGE, .unit_type.range = {UINT32_MAX-2, UINT32_MAX},
      .content_size = sizeof(Record), .content_type = CBS_CONTENT_TYPE_COMPLEX,
      .type.complex = {custom_free, NULL} },
    CBS_UNIT_TYPE_POD(25, Record), CBS_UNIT_TYPE_END_OF_LIST
};
static const CodedBitstreamType codec = { .unit_types = descriptors };
static CodedBitstreamContext context = { .codec = &codec };

AVBufferRef *probe_buffer_ref(const AVBufferRef *ref)
{
    return ++ref_calls == refuse_ref ? NULL : av_buffer_ref(ref);
}

static void custom_free(AVRefStructOpaque opaque, void *object)
{
    frees++;
    last_descriptor = (CodedBitstreamUnitTypeDescriptor *)opaque.c - descriptors;
}

static int custom_clone(void **copy, CodedBitstreamUnit *unit)
{
    clones++;
    if (custom_result < 0)
        return custom_result;
    *copy = av_refstruct_alloc_ext_c(sizeof(Record), 0, (AVRefStructOpaque){.c = &descriptors[1]}, custom_free);
    CHECK(*copy);
    ((Record *)*copy)->marker = ((Record *)unit->content)->marker + 11;
    return custom_result;
}

static void allocation(uint32_t type, int which)
{
    CodedBitstreamUnit unit = { .type = type };
    int before = frees, status = CBS_FUNC(alloc_unit_content)(&context, &unit);
    CHECK(status == (which < 0 ? AVERROR(ENOSYS) : 0));
    if (!status) {
        Record *record = unit.content;
        CHECK(unit.content == unit.content_ref && av_refstruct_exclusive(unit.content_ref));
        CHECK(record && !record->marker && !record->field[0].ref && !record->field[1].ref);
        av_refstruct_unref(&unit.content_ref);
    }
    if (which >= 1 && which <= 3)
        CHECK(frees == before + 1 && last_descriptor == which);
    else
        CHECK(frees == before);
    printf("allocate %u %d %d\n", type, status, frees);
}

/* Borrowed fields and allocation failures can both interrupt a partial clone. */
static void fields(int a, int b, int fail, int writable)
{
    AVBufferRef *buf = av_buffer_alloc(8);
    CHECK(buf);
    Record source = {.marker = 12345};
    int kinds[] = {a, b}, expected = 0, owned = 0;
    for (int i = 0; i < 2; i++) {
        if (kinds[i])
            source.field[i].data = buf->data + i;
        if (kinds[i] == 2) {
            source.field[i].ref = av_buffer_ref(buf);
            CHECK(source.field[i].ref);
        }
        if (expected || !kinds[i])
            continue;
        if (kinds[i] == 1)
            expected = AVERROR(EINVAL);
        else if (++owned == fail)
            expected = AVERROR(ENOMEM);
    }
    int baseline = av_buffer_get_ref_count(buf);
    CodedBitstreamUnit unit = { .type = 12, .content = &source };
    refuse_ref = fail;
    ref_calls = 0;
    int status = writable ? CBS_FUNC(make_unit_writable)(&context, &unit)
                          : CBS_FUNC(make_unit_refcounted)(&context, &unit);
    refuse_ref = 0;
    CHECK(status == expected);
    CHECK(av_buffer_get_ref_count(buf) == baseline + (status ? 0 : owned));
    if (status) {
        CHECK(unit.content == &source && unit.content_ref == NULL);
    } else {
        Record *copy = unit.content;
        CHECK(copy != &source && copy == unit.content_ref && copy->marker == 12345);
        CHECK(CBS_FUNC(make_unit_refcounted)(NULL, &unit) == 0);
        CHECK(CBS_FUNC(make_unit_writable)(NULL, &unit) == 0 && unit.content == copy);
        for (int i = 0; i < 2; i++) {
            CHECK(copy->field[i].data == source.field[i].data);
            if (kinds[i] == 2)
                CHECK(copy->field[i].ref != source.field[i].ref && copy->field[i].ref->data == buf->data);
        }
        copy->marker++;
        CHECK(source.marker == 12345);
        av_refstruct_unref(&unit.content_ref);
    }
    CHECK(av_buffer_get_ref_count(buf) == baseline);
    for (int i = 0; i < 2; i++)
        av_buffer_unref(&source.field[i].ref);
    CHECK(av_buffer_get_ref_count(buf) == 1);
    av_buffer_unref(&buf);
    printf("fields %d %d %d %d %d\n", a, b, fail, writable, status);
}

static void shared_complex(int outcome)
{
    CodedBitstreamUnit unit = {.type = 8};
    CHECK(CBS_FUNC(alloc_unit_content)(&context, &unit) == 0);
    Record *old = av_refstruct_ref(unit.content_ref);
    old->marker = 19;
    int before = clones, freed = frees;
    CHECK(CBS_FUNC(make_unit_refcounted)(NULL, &unit) == 0 && unit.content == old);
    custom_result = outcome;
    int status = CBS_FUNC(make_unit_writable)(&context, &unit);
    CHECK(clones == before + 1 && status == (outcome < 0 ? outcome : 0));
    if (outcome < 0) {
        CHECK(unit.content == old && unit.content_ref == old && !av_refstruct_exclusive(old));
    } else {
        CHECK(unit.content != old && unit.content == unit.content_ref);
        CHECK(((Record *)unit.content)->marker == 30 && old->marker == 19);
        CHECK(av_refstruct_exclusive(unit.content_ref) && av_refstruct_exclusive(old));
    }
    av_refstruct_unref(&unit.content_ref);
    av_refstruct_unref(&old);
    CHECK(frees - freed == (outcome < 0 ? 1 : 2));
    printf("custom %d %d %d %d\n", outcome, status, clones, frees);
}

#ifdef CHECKED_CONTENT
static void byte_order(void)
{
    const uint32_t tags[] = {UINT32_C(0xf0100203), UINT32_MAX, 0};
    for (int big = 0; big <= 1; big++) {
        uint8_t keys[12];
        for (int i = 0; i < 12; i++)
            keys[i] = tags[i / 4] >> (8 * (big ? 3 - i % 4 : i % 4));
        for (int count = -1; count <= 3; count++)
            for (int i = 0; i < 3; i++) {
                uint64_t matched;
                CHECK(VIVE_CBS_ROOT(content_matches)(keys, sizeof(keys), count, tags[i], big, &matched));
                CHECK(matched == (count == -1 ? tags[0] <= tags[i] : i < count));
            }
    }
}
#endif

int main(int argc, char **argv)
{
    for (uint32_t i = 0; i < 60; i++) {
        int d = i == 12 || i == 6 || i == 14 ? 0 : i >= 6 && i <= 21 ? 1
              : i == 51 || i == 0 ? 2 : i == 25 ? 4 : -1;
        allocation(i, d);
    }
    for (int i = 3; i >= 0; i--)
        allocation(UINT32_MAX-i, i == 3 ? -1 : 3);
    for (int writable = 0; writable <= 1; writable++)
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                for (int fail = 0; fail <= (argc > 1 ? 2 : 0); fail++)
                    fields(a, b, fail, writable);
    shared_complex(0);
    shared_complex(7);
    shared_complex(AVERROR(EIO));
    Record source = {.marker = 71};
    CodedBitstreamUnit unit = {.type = 25, .content = &source};
    CHECK(CBS_FUNC(make_unit_writable)(&context, &unit) == 0);
    CHECK(unit.content != &source && ((Record *)unit.content)->marker == 71);
    av_refstruct_unref(&unit.content_ref);
    unit = (CodedBitstreamUnit){.type = 51, .content = &source};
    CHECK(CBS_FUNC(make_unit_refcounted)(&context, &unit) == AVERROR_PATCHWELCOME);
    CHECK(unit.content == &source && !unit.content_ref);
    CodedBitstreamType empty = {0};
    CodedBitstreamContext no_table = {.codec = &empty};
    CHECK(CBS_FUNC(make_unit_writable)(&no_table, &unit) == AVERROR(ENOSYS));
    unit = (CodedBitstreamUnit){.type = 12};
    av_max_alloc(1);
    CHECK(CBS_FUNC(alloc_unit_content)(&context, &unit) == AVERROR(ENOMEM));
    CHECK(!unit.content && !unit.content_ref);
    unit.content = &source;
    CHECK(CBS_FUNC(make_unit_refcounted)(&context, &unit) == AVERROR(ENOMEM));
    CHECK(unit.content == &source && !unit.content_ref);
    av_max_alloc(INT_MAX);
#ifdef CHECKED_CONTENT
    byte_order();
#endif
    return 0;
}
