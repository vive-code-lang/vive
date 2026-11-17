/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run stock and Surface on identical live picture addresses, preserving debug
 * pointer text as well as all decoder state, including inactive array slots. */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/h264_refs.c"
#include "marking_adapter.h"

typedef struct {
    H264Context h;
    AVCodecContext av;
    AVFrame f[H264_MAX_PICTURE_COUNT];
    PPS pps[3];
    SPS sps;
} Fixture;

static char logs[2][65536];
static int selected;
static size_t logsize;
static uint32_t rng;

static uint32_t pick(unsigned limit)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng % limit;
}

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    size_t room = sizeof(logs[0]) - logsize;
    int written = snprintf(logs[selected] + logsize, room, "[%d]", level);
    if (written < 0 || (size_t)written >= room)
        abort();
    logsize += written;
    room -= written;
    written = vsnprintf(logs[selected] + logsize, room, fmt, args);
    if (written < 0 || (size_t)written >= room)
        abort();
    logsize += written;
}

static void setup(Fixture *f, unsigned seq)
{
    rng = seq + 1234567;
    memset(f, 0, sizeof(*f));
    H264Context *h = &f->h;
    h->avctx = &f->av;
    h->ps.sps = seq % 127 ? &f->sps : NULL;
    f->sps.ref_frame_count = pick(12);
    f->sps.log2_max_frame_num = 4 + pick(13);
    f->av.debug = seq & 1 ? FF_DEBUG_MMCO : 0;
    f->av.err_recognition = seq & 2 ? AV_EF_EXPLODE : 0;
    f->av.has_b_frames = pick(3);
    h->has_recovery_point = pick(2);
    h->first_field = pick(2);
    h->picture_structure = 1 + pick(3);
    h->explicit_ref_marking = seq % 4 != 0;
    h->poc.frame_num = pick(16);
    h->frame_recovered = pick(4);
    for (int i = 0; i < FF_ARRAY_ELEMS(f->pps); i++) {
        f->pps[i].ref_count[0] = pick(5);
        f->pps[i].ref_count[1] = pick(3);
        h->ps.pps_list[pick(FF_ARRAY_ELEMS(h->ps.pps_list))] = &f->pps[i];
    }
    for (int i = 0; i < FF_ARRAY_ELEMS(h->last_pocs); i++)
        h->last_pocs[i] = 17 + i;
    for (int i = 0; i < FF_ARRAY_ELEMS(h->DPB); i++) {
        H264Picture *p = &h->DPB[i];
        p->f = &f->f[i];
        p->f->pict_type = 1 + pick(3);
        p->f->data[0] = (uint8_t *)&f->f[i];
        p->frame_num = i;
        p->poc = i + 128;
        p->invalid_gap = pick(5) == 0;
        p->recovered = pick(4);
    }
    h->short_ref_count = pick(8);
    for (int i = 0; i < h->short_ref_count; i++) {
        H264Picture *p = &h->DPB[i];
        p->reference = 1 + pick(3);
        h->short_ref[i] = p;
    }
    h->long_ref_count = pick(6);
    for (int i = 0; i < h->long_ref_count; i++) {
        H264Picture *p = &h->DPB[8+i];
        p->reference = 1 + pick(3);
        p->long_ref = 1;
        h->long_ref[i*2] = p;
    }
    for (int i = 0; i < 3; i++)
        h->delayed_pic[i] = &h->DPB[pick(16)];
    h->cur_pic_ptr = &h->DPB[16];
    if (seq % 3 == 0 && h->short_ref_count)
        h->cur_pic_ptr = h->short_ref[0];
    else if (seq % 3 == 1 && h->long_ref_count)
        h->cur_pic_ptr = h->long_ref[0];
    else
        h->cur_pic_ptr->frame_num = pick(24);
    h->nb_mmco = pick(10);
    for (int i = 0; i < FF_ARRAY_ELEMS(h->mmco); i++) {
        MMCO *c = &h->mmco[i];
        c->opcode = 1 + pick(6);
        c->short_pic_num = pick(24);
        c->long_arg = pick(c->opcode == MMCO_SET_MAX_LONG ? 17 :
                           c->opcode == MMCO_LONG2UNUSED && FIELD_PICTURE(h) ? 32 : 16);
    }
}

int main(void)
{
    Fixture *f = malloc(sizeof(*f)), *before = malloc(sizeof(*f)), *expected = malloc(sizeof(*f));
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(capture);
    for (unsigned n = 0; n < 8192; n++) {
        setup(f, n);
        memcpy(before, f, sizeof(*f));
        selected = 0;
        logs[0][logsize = 0] = 0;
        int a = ff_h264_execute_ref_pic_marking(&f->h);
        memcpy(expected, f, sizeof(*f));
        memcpy(f, before, sizeof(*f));
        selected = 1;
        logs[1][logsize = 0] = 0;
        int b = avc_execute_ref_pic_marking(&f->h);
        if (a != b || memcmp(f, expected, sizeof(*f)) || strcmp(logs[0], logs[1])) {
            fprintf(stderr, "case %u status %d / %d; counts %d,%d / %d,%d\nstock %s\nSurface %s\n",
                    n, a,b,expected->h.short_ref_count,expected->h.long_ref_count,
                    f->h.short_ref_count,f->h.long_ref_count,logs[0],logs[1]);
            return 1;
        }
    }
    free(f);
    free(before);
    free(expected);
    puts("8192 MMCO histories matched complete decoder/object state, status and diagnostics");
    return 0;
}
