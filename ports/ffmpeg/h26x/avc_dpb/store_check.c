/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Reuse the pinned, registered types and AVFrame ownership. Keeping the
 * picture addresses fixed lets a byte comparison check the actual loans,
 * plane pointers, field strides and FFmpeg's pointer-valued diagnostics. */
#include "libavcodec/h264_refs.c"
#define print_short_term              checked_print_short
#define print_long_term               checked_print_long
#define pic_num_extract               checked_pic_num
#define find_short                    checked_find_short
#define remove_short_at_index         checked_remove_at
#define remove_short                  checked_remove_short
#define remove_long                   checked_remove_long
#define ff_h264_remove_all_refs       checked_clear
#define ff_h264_build_ref_list        checked_build
#include "store_adapter.h"
#include "reorder_adapter.h"
#undef ff_h264_build_ref_list
#undef ff_h264_remove_all_refs

enum { N = 8 };
static H264Context h;
static H264SliceContext sl;
static AVCodecContext codec;
static H264Picture pic[N];
static AVFrame *frames[N], *ec, *grain;
static unsigned rng;
static char logbuf[8192];
static size_t logpos;

static unsigned draw(void) { return (rng = 1664525 * rng + 1013904223) >> 8; }

static void capture(void *ctx, int level, const char *fmt, va_list args)
{
    int n = vsnprintf(logbuf + logpos, sizeof(logbuf) - logpos, fmt, args);
    if (n > 0)
        logpos = FFMIN(logpos + n, sizeof(logbuf) - 1);
}

static void initialize(unsigned seed, int clear)
{
    rng = seed;
    memset(&h, 0, sizeof(h));
    memset(&sl, 0, sizeof(sl));
    memset(pic, 0, sizeof(pic));
    h.avctx = &codec;
    codec.err_recognition = draw() & 1 ? AV_EF_EXPLODE : 0;
    codec.debug = draw() % 3 == 0 ? FF_DEBUG_MMCO : 0;
    h.picture_structure = 1 + draw() % 3;
    h.mb_aff_frame = h.picture_structure == PICT_FRAME && (draw() & 1);
    h.noref_gray = (int)(draw() % 3) - 1;
    h.non_gray = draw() & 1;
    h.cur_pic_ptr = &pic[N - 1];
    h.last_pic_for_ec.f = h.last_pic_for_ec.tf.f = ec;
    h.last_pic_for_ec.f_grain = grain;
    if (clear && (seed & 1))
        av_frame_ref(ec, frames[N - 1]);
    for (int i = 0; i < N; i++) {
        pic[i].f = pic[i].tf.f = frames[i];
        frames[i]->width  = i != N - 1 && draw() % 11 == 0 ? 48 : 32;
        pic[i].frame_num = (seed + i) % 16;
        pic[i].poc = (int)(draw() % 35) - 17;
        pic[i].field_poc[0] = pic[i].poc - 1;
        pic[i].field_poc[1] = pic[i].poc + 1;
        pic[i].reference = 1 + draw() % 3;
        pic[i].gray = !(draw() % 4);
    }
    h.short_ref_count = draw() % 5;
    for (unsigned i = 0; i < h.short_ref_count; i++)
        h.short_ref[i] = &pic[i];
    for (int i = h.short_ref_count; i < N - 1; i++)
        if (draw() & 1) {
            h.long_ref[2 * i] = &pic[i];
            pic[i].long_ref = 1;
            h.long_ref_count++;
        }
    h.delayed_pic[0] = &pic[draw() % (N - 1)];
    h.delayed_pic[1] = &pic[draw() % (N - 1)];
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(h.last_pocs); i++)
        h.last_pocs[i] = i + 8;
    sl.slice_type_nos = draw() & 1 ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
    sl.list_count = 1 + (sl.slice_type_nos == AV_PICTURE_TYPE_B);
    sl.curr_pic_num = draw() % 16;
    sl.max_pic_num = 16;
    for (int j = 0; j < sl.list_count; j++) {
        sl.ref_count[j] = 1 + draw() % 5;
        sl.nb_ref_modifications[j] = draw() % (sl.ref_count[j] + 1);
        for (int i = 0; i < sl.nb_ref_modifications[j]; i++) {
            sl.ref_modifications[j][i].op = draw() % 3;
            sl.ref_modifications[j][i].val = draw() % 7 == 0 ? UINT_MAX : draw() % 34;
        }
    }
    logbuf[logpos = 0] = 0;
}

typedef struct Observation {
    int status, shorts, longs, kept_for_ec;
    H264Ref lists[2][48], defaults[2];
    H264Picture *shorts_by_id[32], *longs_by_id[32];
    int pocs[FF_ARRAY_ELEMS(h.last_pocs)], refs[N], ids[N], long_ref[N];
    char log[sizeof(logbuf)];
} Observation;

static void observe(Observation *o, unsigned seed, int clear, int checked)
{
    initialize(seed, clear);
    memset(o, 0, sizeof(*o));
    if (clear)
        (checked ? checked_clear : ff_h264_remove_all_refs)(&h);
    else
        o->status = (checked ? checked_build : ff_h264_build_ref_list)(&h, &sl);
    o->shorts = h.short_ref_count;
    o->longs = h.long_ref_count;
    o->kept_for_ec = ec->buf[0] != NULL;
    memcpy(o->lists, sl.ref_list, sizeof(sl.ref_list));
    memcpy(o->defaults, h.default_ref, sizeof(h.default_ref));
    memcpy(o->shorts_by_id, h.short_ref, sizeof(h.short_ref));
    memcpy(o->longs_by_id, h.long_ref, sizeof(h.long_ref));
    memcpy(o->pocs, h.last_pocs, sizeof(h.last_pocs));
    for (int i = 0; i < N; i++) {
        o->refs[i] = pic[i].reference;
        o->ids[i] = pic[i].pic_id;
        o->long_ref[i] = pic[i].long_ref;
    }
    memcpy(o->log, logbuf, logpos + 1);
    if (ec->buf[0])
        ff_h264_unref_picture(&h.last_pic_for_ec);
}

int main(void)
{
    av_log_set_callback(capture);
    for (int i = 0; i < N; i++) {
        AVFrame *f = frames[i] = av_frame_alloc();
        f->format = AV_PIX_FMT_YUV420P;
        f->width = f->height = 32;
        if (av_frame_get_buffer(f, 0) < 0)
            return 1;
    }
    ec = av_frame_alloc();
    grain = av_frame_alloc();
    unsigned ok = 0, invalid = 0, missing = 0, retained = 0;
    for (unsigned seed = 1; seed <= 3000; seed++) {
        for (int clear = 0; clear < 2; clear++) {
            Observation a, b;
            observe(&a, seed, clear, 0);
            observe(&b, seed, clear, 1);
            if (memcmp(&a, &b, sizeof(a))) {
                fprintf(stderr, "seed %u, clear %d: stock %d vs Surface %d\n%s\n%s\n",
                        seed, clear, a.status, b.status, a.log, b.log);
                return 1;
            }
            if (clear)
                retained += a.kept_for_ec;
            else if (!a.status)
                ok++;
            else if (a.status == AVERROR_INVALIDDATA)
                invalid++;
            else
                missing++;
        }
    }
    for (int i = 0; i < N; i++)
        av_frame_free(&frames[i]);
    av_frame_free(&ec);
    av_frame_free(&grain);
    printf("3000 reorder/repair histories (%u accepted, %u invalid, %u unavailable) and "
           "3000 flushes (%u retained EC frames) matched stock\n", ok, invalid, missing, retained);
    return 0;
}
