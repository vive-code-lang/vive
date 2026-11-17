/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compile against the pinned, unmodified source and its configured libraries. */
#define pic_as_field stock_field
#define ref_from_h264pic stock_project
#define mismatches_ref stock_mismatch
#define h264_initialise_ref_list stock_initial
#define h264_fill_mbaff_ref_list stock_mbaff
#include "libavcodec/h264_refs.c"
#undef pic_as_field
#undef ref_from_h264pic
#undef mismatches_ref
#undef h264_initialise_ref_list
#undef h264_fill_mbaff_ref_list
#include "lists_adapter.h"

enum { PICTURES = 17 };
static uint32_t rng = 0x204866;
static unsigned discards;
static uint8_t planes[PICTURES][3][256];
static H264Picture pics[PICTURES];
static AVFrame frames[PICTURES];
static AVBufferRef *backing[PICTURES];
static H264Ref expect[2][48], defaults[2];
static H264Context h;
static H264SliceContext sl;

static unsigned draw(unsigned n)
{
    rng = rng * 1664525 + 1013904223;
    return (rng >> 8) % n;
}

static int32_t order_count(void)
{
    unsigned value = draw(31);
    return value == 29 ? INT_MIN : value == 30 ? INT_MAX : (int)value - 14;
}

static void capture(void *ctx, int level, const char *fmt, va_list ap)
{
    if (!strcmp(fmt, "Discarding mismatching reference\n"))
        discards++;
}

static void seed_ref(H264Ref *r, unsigned i)
{
    H264Picture *p = &pics[(i + 3) % PICTURES];
    r->parent = p;
    r->reference = i & 3;
    r->poc = 7 - (int)i;
    r->pic_id = 100 + i;
    for (int j = 0; j < 3; ++j) {
        r->data[j] = p->f->data[j] + 1;
        r->linesize[j] = p->f->linesize[j] + 3;
    }
}

static void reset_refs(void)
{
    for (int j = 0; j < 2; ++j) {
        seed_ref(&h.default_ref[j], j + 19);
        for (int i = 0; i < 48; ++i)
            seed_ref(&sl.ref_list[j][i], i + 48 * j);
    }
    for (int i = 0; i < PICTURES; i++)
        pics[i].pic_id = 90 - i;
}

static int check(unsigned trial)
{
    int ids[PICTURES], expected_discards;
    h.cur_pic_ptr = &pics[0];
    h.picture_structure = trial % 3 + 1;
    sl.slice_type_nos = trial & 1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
    sl.list_count = 1 + (sl.slice_type_nos == AV_PICTURE_TYPE_B);
    sl.ref_count[0] = draw(17);
    sl.ref_count[1] = draw(17);
    h.short_ref_count = draw(9);
    memset(h.long_ref, 0, sizeof(h.long_ref));
    for (int i = 1; i <= h.short_ref_count; i++)
        h.short_ref[i - 1] = &pics[i];
    for (int i = 9; i < PICTURES; i++)
        if (draw(3))
            h.long_ref[draw(16)] = &pics[i];
    for (int i = 0; i < PICTURES; i++) {
        H264Picture *p = &pics[i];
        AVFrame *f = &frames[i];
        p->f = f;
        p->reference = draw(4);
        p->frame_num = draw(65536);
        p->poc = order_count();
        p->field_poc[0] = order_count();
        p->field_poc[1] = order_count();
        f->buf[0] = backing[trial % 8 == 0 ? 0 : draw(PICTURES)];
        f->width = 16 + (draw(21) == 0);
        f->height = 16 + (draw(23) == 0);
        f->format = draw(31) == 0;
        for (int j = 0; j < 3; ++j) {
            f->data[j] = planes[i][j] + 128;
            f->linesize[j] = (int)draw(59) - 29;
        }
    }
    reset_refs();
    discards = 0;
    stock_initial(&h, &sl);
    expected_discards = discards;
    memcpy(expect, sl.ref_list, sizeof(expect));
    memcpy(defaults, h.default_ref, sizeof(defaults));
    for (int i = 0; i < PICTURES; i++)
        ids[i] = pics[i].pic_id;
    reset_refs();
    discards = 0;
    h264_initialise_ref_list(&h, &sl);
    if (memcmp(expect, sl.ref_list, sizeof(expect)) ||
        memcmp(defaults, h.default_ref, sizeof(defaults)) ||
        expected_discards != discards)
        return 1;
    for (int i = 0; i < PICTURES; i++)
        if (ids[i] != pics[i].pic_id)
            return 2;

    reset_refs();
    stock_mbaff(&sl);
    memcpy(expect, sl.ref_list, sizeof(expect));
    reset_refs();
    h264_fill_mbaff_ref_list(&sl);
    return memcmp(expect, sl.ref_list, sizeof(expect)) ? 3 : 0;
}

int main(void)
{
    av_log_set_callback(capture);
    for (int i = 0; i < PICTURES; i++) {
        backing[i] = av_buffer_alloc(1);
        if (!backing[i])
            return 1;
    }
    for (unsigned trial = 0; trial < 12000; trial++) {
        int mismatch = check(trial);
        if (mismatch) {
            fprintf(stderr, "trial %u list mismatch %d\n", trial, mismatch);
            return 1;
        }
    }
    for (int i = 0; i < PICTURES; i++)
        av_buffer_unref(&backing[i]);
    puts("12000 initial lists and 12000 MBAFF expansions matched stock");
    return 0;
}
