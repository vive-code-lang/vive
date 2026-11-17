/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#ifdef PROBE_FORMAT
#include "libavformat/cbs.h"
#else
#include "libavcodec/cbs.h"
#endif
#include "libavcodec/cbs_internal.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static unsigned sequence, freed_buffers, freed_contents;
static uint32_t random_state = 0xa784b21u;

static unsigned next(void)
{
    random_state = 1664525 * random_state + 1013904223;
    return random_state;
}

static void release_bytes(void *unused, uint8_t *bytes)
{
    freed_buffers++;
    av_free(bytes);
}

static void release_content(AVRefStructOpaque unused, void *content)
{
    freed_contents++;
}

static int insert(CodedBitstreamFragment *f, int pos, unsigned id, int kind,
                  size_t limit)
{
    static uint8_t static_content;
    int ret;
    if (kind < 2) {
        uint8_t *ref = kind ? av_refstruct_alloc_ext(4, 0, NULL, release_content) : NULL;
        uint8_t *ptr = ref ? ref + 2 : &static_content;
        *ptr = id;
        av_max_alloc(limit);
        ret = CBS_FUNC(insert_unit_content)(f, pos, id, ptr, ref);
        av_max_alloc(INT_MAX);
        av_refstruct_unref(&ref);
    } else {
        uint8_t *data = av_malloc(16);
        AVBufferRef *buf = kind == 2 ? av_buffer_create(data, 16, release_bytes, NULL, 0) : NULL;
        const unsigned offset = buf ? 3 : 0;
        memset(data, id, 16);
        av_max_alloc(limit);
        ret = CBS_FUNC(append_unit_data)(f, id, data + offset, 16 - offset, buf);
        av_max_alloc(INT_MAX);
        if (buf) {
            printf("input:%d\n", av_buffer_get_ref_count(buf));
            av_buffer_unref(&buf);
        }
    }
    return ret;
}

static int should_discard(CodedBitstreamContext *ctx, const CodedBitstreamUnit *unit,
                          enum AVDiscard skip)
{
    printf("consider:%u:%d\n", unit->type, (int)skip);
    return (unit->type & 3) == (uintptr_t)ctx->priv_data;
}

static void snapshot(CodedBitstreamFragment *f, int ret)
{
    printf("%u:%d:%d/%d:%d,%d,%zu,%zu:%u,%u", sequence++, ret, f->nb_units, f->nb_units_allocated,
           !!f->data_ref, !!f->units, f->data_size, f->data_bit_padding, freed_buffers, freed_contents);
    for (int i = 0; i < f->nb_units; i++) {
        CodedBitstreamUnit *u = f->units + i;
        printf(" %u/%d,%td/%d,%td/%zu,%zu", u->type, u->content ? *(uint8_t *)u->content : -1,
               u->content_ref ? (uint8_t *)u->content - (uint8_t *)u->content_ref : -1,
               u->data ? *u->data : -1, u->data_ref ? u->data - u->data_ref->data : -1,
               u->data_size, u->data_bit_padding);
    }
    putchar('\n');
}

int main(void)
{
    const CodedBitstreamType filter = { .discarded_unit = should_discard }, no_filter = {0};
    CodedBitstreamContext ctx = { .codec = &filter };
    CodedBitstreamFragment f = {0};

    /* Refuse first the input reference, then the next unit array after the
     * reference was acquired, for both adopted and retained bytes. */
    for (unsigned kind = 0; kind < 4; kind++) {
        snapshot(&f, insert(&f, -1, 101, 1, INT_MAX));
        snapshot(&f, insert(&f, 0, 102, kind, 1));
        snapshot(&f, insert(&f, 0, 103, kind, 2 * sizeof(CodedBitstreamUnit)));
        snapshot(&f, insert(&f, 0, 104, kind, INT_MAX));
        CBS_FUNC(fragment_free)(&f);
        snapshot(&f, 0);
    }
    for (unsigned i = 0; i < 2200; i++) {
        unsigned choice = next() >> 16, op = choice % 16;
        int ret = 0;
        if (op < 9) {
            int pos = op < 2 ? -1 : (int)(next() % (f.nb_units + 1));
            ret = insert(&f, pos, i, choice % 4, INT_MAX);
        } else if (op < 11 && f.nb_units) {
            CBS_FUNC(delete_unit)(&f, next() % f.nb_units);
        } else if (op == 11) {
            CBS_FUNC(fragment_reset)(&f);
        } else if (op == 12) {
            CBS_FUNC(fragment_free)(&f);
        } else if (op == 13 && !f.data_ref) {
            f.data_ref = av_buffer_alloc(8);
            f.data = f.data_ref->data + 1;
            f.data_size = 5;
            f.data_bit_padding = 3;
        } else {
            ctx.codec = choice & 128 ? &filter : &no_filter;
            ctx.priv_data = (void *)(uintptr_t)((choice >> 2) % 5);
            CBS_FUNC(discard_units)(&ctx, &f, AVDISCARD_NONKEY,
                                    choice & 64 ? DISCARD_FLAG_KEEP_NON_VCL : 0);
        }
        snapshot(&f, ret);
    }
    CBS_FUNC(fragment_free)(&f);
    snapshot(&f, 0);
    return 0;
}
