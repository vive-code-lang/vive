/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the real scheduler's requested progress without blocking a test
 * thread. The public decoder separately exercises the actual thread waits. */
#define ff_thread_await_progress test_await_progress
#define await_references original_waits
#include "libavcodec/h264_mb.c"
#undef await_references
#include "avc_wait_adapter.h"
#undef ff_thread_await_progress

typedef struct Wait { const ThreadFrame *frame; int row, field; } Wait;
static H264Context h;
static H264SliceContext sl;
static H264Picture pics[12];
static unsigned progress[9], seed = 0xa390aU, nwaits;
static Wait waits[192];

void test_await_progress(const ThreadFrame *f, int row, int field)
{
    waits[nwaits++] = (Wait){ f, row, field };
}

static unsigned draw(void) { return (seed = seed * 1664525 + 1013904223) >> 8; }

int main(void)
{
    uint32_t type;
    h.cur_pic.mb_type = &type;
    unsigned total = 0, minus_one = 0, no_wait = 0;
    for (int sample = 0; sample < 18000; sample++) {
        type = (8U << (sample % 4)) | (draw() & 0xf000);
        h.mb_height = 1 + (int)(draw() % 3000);
        h.picture_structure = 1 + (int)(draw() % 3);
        h.cur_pic.tf.progress = (void *)&progress[draw() % 9];
        sl.mb_y = sample % 4 ? (int)(draw() % h.mb_height) : 0;
        sl.list_count = 1 + draw() % 2;
        sl.mb_field_decoding_flag = draw() & 1;
        sl.mb_mbaff = sl.mb_field_decoding_flag && (draw() & 1);
        for (int i = 0; i < 4; i++)
            sl.sub_mb_type[i] = (8U << (draw() % 4)) | (draw() & 0xf000);
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(pics); i++) {
            pics[i].tf.progress = (void *)&progress[draw() % 9];
            pics[i].field_picture = draw() & 1;
            pics[i].reference = 3;
        }
        for (int list = 0; list < 2; list++) {
            for (int i = 0; i < 48; i++) {
                sl.ref_list[list][i].parent = &pics[draw() % FF_ARRAY_ELEMS(pics)];
                sl.ref_list[list][i].reference = h.picture_structure == PICT_FRAME ? 3 : 1 + draw() % 2;
            }
            for (unsigned i = 0; i < FF_ARRAY_ELEMS(sl.ref_cache[0]); i++) {
                sl.ref_cache[list][i] = draw() % 48;
                sl.mv_cache[list][i][1] = (int16_t)(uint16_t)draw();
            }
        }
        nwaits = 0;
        original_waits(&h, &sl);
        const unsigned n = nwaits;
        Wait expected[FF_ARRAY_ELEMS(waits)];
        memcpy(expected, waits, sizeof(Wait) * n);
        nwaits = 0;
        await_references(&h, &sl);
        if (nwaits != n) {
            fprintf(stderr, "case %d: expected %u waits, got %u\n", sample, n, nwaits);
            return 1;
        }
        for (unsigned i = 0; i < n; i++) {
            Wait a = expected[i], b = waits[i];
            if (a.frame != b.frame || a.row != b.row || a.field != b.field) {
                fprintf(stderr, "case %d wait %u: expected %d/%d got %d/%d\n",
                        sample, i, a.row, a.field, b.row, b.field);
                return 1;
            }
            minus_one += a.row == -1;
        }
        total += n;
        no_wait += !n;
    }
    printf("18000 macroblocks matched %u ordered waits, including %u bottom-field row -1 "
           "requests and %u empty schedules\n", total, minus_one, no_wait);
    return 0;
}
