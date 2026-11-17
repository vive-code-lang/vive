/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Compare complete public ERContext calls against the pinned software decoder. */
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavcodec/error_resilience.h"
#include "libavcodec/threadframe.h"
#include "libavcodec/threadprogress.h"

static int fail_at, attempts, live;

static void *watch_alloc(void *p) { live += p != NULL; return p; }
static void *test_zero(size_t n)
{
    return ++attempts == fail_at ? NULL : watch_alloc(av_mallocz(n));
}
static void *test_array(size_t n, size_t size)
{
    return ++attempts == fail_at ? NULL : watch_alloc(av_malloc_array(n, size));
}
static void *test_calloc(size_t n, size_t size)
{
    return ++attempts == fail_at ? NULL : watch_alloc(av_calloc(n, size));
}
static void test_free(void *ptr)
{
    void *p;
    memcpy(&p, ptr, sizeof(p));
    live -= p != NULL;
    av_freep(ptr);
}

static void frame_wait(const ThreadFrame *, int, int);
static void progress_wait(const ThreadProgress *, int);
int stock_init(ERContext *);
void stock_start(ERContext *);
void stock_slice(ERContext *, int, int, int, int, int);
void stock_end(ERContext *, int *);

#define av_mallocz test_zero
#define av_malloc_array test_array
#define av_calloc test_calloc
#define av_freep test_free
#define ff_thread_await_progress frame_wait
#define ff_thread_progress_await progress_wait
#define ff_er_init stock_init
#define ff_er_frame_start stock_start
#define ff_er_add_slice stock_slice
#define ff_er_frame_end stock_end
#define er_supported stock_supported
#define set_mv_strides stock_strides
#define put_dc stock_paint
#define guess_dc stock_dc
#define filter181 stock_smooth
#define h_block_filter stock_horizontal
#define v_block_filter stock_vertical
#define guess_mv stock_motion
#define is_intra_more_likely stock_intra
#include "libavcodec/error_resilience.c"
#undef ff_er_init
#undef ff_er_frame_start
#undef ff_er_add_slice
#undef ff_er_frame_end
#undef er_supported
#undef set_mv_strides
#undef put_dc
#undef guess_dc
#undef filter181
#undef h_block_filter
#undef v_block_filter
#undef guess_mv
#undef is_intra_more_likely
#include "error_resilience_adapter.h"

enum { W = 13, H = 10, S = W + 3, CELLS = S * H, DC = (2 * W + 4) * (2 * H + 2),
       MOTION = (4 * W + 4) * (4 * H + 2), PITCH = W * 16 + 13,
       PLANE = PITCH * (H + 1) * 16 };

typedef struct Event {
    int kind, ref, dir, type, x, y, intra, skipped, mv[2][4][2];
} Event;

typedef struct Fixture {
    ERContext er;
    AVCodecContext av;
    AVFrame frames[3];
    ThreadFrame thread_frame;
    ThreadProgress progress;
    int map[CELLS + 1], flags, nalloc, remaining;
    uint8_t skip[CELLS], intra[CELLS], status[CELLS], work[CELLS * (4 * sizeof(int) + 1)];
    uint32_t types[CELLS];
    int16_t dc[3][DC], motion[3][2][MOTION][2];
    int8_t ref[3][2][4 * CELLS];
    uint8_t pixels[3][3][PLANE];
    Event *trace;
    size_t ntrace, capacity;
} Fixture;

static Fixture runs[2], *active;
static int trial, checks;
static unsigned long long decodes, waits;

static void die(const char *what, size_t i)
{
    fprintf(stderr, "public ER case %d, %s at %zu\n", trial, what, i);
    exit(1);
}

static Event *event(int kind)
{
    if (active->ntrace == active->capacity) {
        active->capacity = 2 * active->capacity + 1;
        active->trace = realloc(active->trace, active->capacity * sizeof(Event));
        if (!active->trace)
            abort();
    }
    Event *e = &active->trace[active->ntrace++];
    *e = (Event){ .kind = kind };
    return e;
}

static void frame_wait(const ThreadFrame *tf, int row, int field)
{
    Event *e = event('F'); e->y = row; e->x = field;
}
static void progress_wait(const ThreadProgress *progress, int row)
{
    event('P')->y = row;
}
static void reconstruct(void *opaque, int ref, int dir, int type, int (*mv)[2][4][2],
                        int x, int y, int intra, int skipped)
{
    Fixture *r = opaque;
    Event *e = event('D');
    e->ref = ref; e->dir = dir; e->type = type; e->x = x; e->y = y;
    e->intra = intra; e->skipped = skipped;
    memcpy(e->mv, *mv, sizeof(e->mv));
    for (int p = 0; p < 3; p++) {
        const AVFrame *f = &r->frames[0];
        if (!f->data[p])
            continue;
        const int n = p ? 8 : 16;
        uint8_t *row = f->data[p] + n * (x + y * f->linesize[p]);
        for (int j = 0; j < n; j++, row += f->linesize[p])
            for (int i = 0; i < n; i++)
                row[i] = x * 7 + y * 19 + i + 5 * j + 3 * (*mv)[0][0][0] +
                         (*mv)[1][0][1] + ref + dir;
    }
}

static int sad(MPVEncContext *unused, const uint8_t *a, const uint8_t *b,
               ptrdiff_t stride, int height)
{
    int total = 0;
    for (int y = 0; y < height; y++, a += stride, b += stride)
        for (int x = 0; x < 16; x++)
            total += abs(a[x] - b[x]);
    return total;
}

static void setup(Fixture *r, int seed)
{
    free(r->trace);
    memset(r, 0, sizeof(*r));
    ERContext *s = &r->er;
    const int w = seed % 7 ? 6 : W, h = seed % 7 ? 5 : H;
    s->avctx = &r->av; s->mb_width = w; s->mb_height = h; s->mb_stride = w + 3;
    s->b8_stride = 2 * w + 1; s->mb_num = w * h; s->mb_index2xy = r->map;
    for (int i = 0; i < s->mb_num; i++) r->map[i] = i % w + i / w * s->mb_stride;
    r->map[s->mb_num] = r->map[s->mb_num - 1] + 1;
    s->error_status_table = r->status; s->er_temp_buffer = r->work;
    s->mbskip_table = r->skip; s->mbintra_table = r->intra;
    s->sad = sad; s->decode_mb = reconstruct; s->opaque = r;
    s->partitioned_frame = seed & 1; s->quarter_sample = 1;
    r->av.codec_id = seed % 3 == 0 ? AV_CODEC_ID_H264 :
                     seed % 3 == 1 ? AV_CODEC_ID_MPEG4 : AV_CODEC_ID_MPEG2VIDEO;
    r->av.height = 16 * h; r->av.width = 16 * w;
    r->av.error_concealment = FF_EC_GUESS_MVS | FF_EC_DEBLOCK;
    if (seed & 2) r->av.error_concealment |= FF_EC_FAVOR_INTER;
    r->av.err_recognition = AV_EF_EXPLODE;
    r->flags = FF_DECODE_ERROR_INVALID_BITSTREAM;
    const int gray = seed % 8 == 3;
    const int backward = seed % 5 == 4;
    ERPicture *pictures[] = { &s->cur_pic, &s->last_pic, &s->next_pic };
    for (int p = 0; p < 3; p++) {
        AVFrame *f = &r->frames[p];
        f->width = r->av.width; f->height = r->av.height;
        f->format = gray ? AV_PIX_FMT_GRAY8 : AV_PIX_FMT_YUV420P;
        f->pict_type = (enum AVPictureType[]){ AV_PICTURE_TYPE_B, AV_PICTURE_TYPE_P, AV_PICTURE_TYPE_I }[seed % 3];
        f->decode_error_flags = FF_DECODE_ERROR_MISSING_REFERENCE;
        ERPicture *pic = pictures[p];
        pic->f = f; pic->progress = &r->progress; pic->tf = seed & 1 ? &r->thread_frame : NULL;
        pic->mb_type = r->types;
        for (int plane = 0; plane < 3; plane++) {
            int pitch = PITCH - 2 * plane;
            f->linesize[plane] = backward ? -pitch : pitch;
            f->data[plane] = gray && plane ? NULL : r->pixels[p][plane] +
                             (backward ? (16 * (H + 1) - 1) * pitch : 0);
            for (int i = 0; i < PLANE; i++)
                r->pixels[p][plane][i] = (i / 7 + i * 13 + 17 * p + plane * 11 + seed) & 255;
        }
        for (int l = 0; l < 2; l++) {
            pic->motion_val[l] = r->motion[p][l]; pic->ref_index[l] = r->ref[p][l];
            for (int i = 0; i < MOTION; i++) {
                r->motion[p][l][i][0] = (i * 17 + l + seed) % 29 - 14;
                r->motion[p][l][i][1] = (i * 19 + p + seed) % 37 - 18;
            }
            for (int i = 0; i < 4 * CELLS; i++) r->ref[p][l][i] = (i + seed) % 3;
        }
        s->dc_val[p] = r->dc[p];
        for (int i = 0; i < DC; i++) r->dc[p][i] = (i * 13 + 21 * p) % 2041;
    }
    for (int i = 0; i < CELLS; i++) {
        r->skip[i] = (i + seed) % 5 == 1; r->intra[i] = 0xa5; r->status[i] = 0x58;
        r->types[i] = (i + seed) % 3 ? MB_TYPE_16x16 | MB_TYPE_FORWARD_MV : MB_TYPE_INTRA4x4;
    }
    memset(r->work, 0x84, sizeof(r->work));
    atomic_init(&s->error_count, 27); s->error_occurred = 1;
}

static void compare_bytes(const char *label, const void *a, const void *b, size_t n)
{
    const uint8_t *p = a, *q = b;
    if (!memcmp(p, q, n)) return;
    for (size_t i = 0; i < n; i++) if (p[i] != q[i]) die(label, i);
}
static int presence(const ERPicture *p)
{
    return !!p->f | (!!p->tf << 1) | (!!p->progress << 2) | (!!p->mb_type << 3) |
           (!!p->ref_index[0] << 4) | (!!p->motion_val[0] << 5) |
           (!!p->ref_index[1] << 6) | (!!p->motion_val[1] << 7) | (p->field_picture << 8);
}

static void compare(int pictures)
{
    const Fixture *a = &runs[0], *b = &runs[1];
    if (atomic_load(&a->er.error_count) != atomic_load(&b->er.error_count) ||
        a->er.error_occurred != b->er.error_occurred)
        die("slice counter", 0);
    compare_bytes("slice status", a->status, b->status, sizeof(a->status));
    if (!pictures) return;
#define SAME(field) compare_bytes(#field, a->field, b->field, sizeof(a->field))
    SAME(skip); SAME(intra); SAME(types); SAME(dc); SAME(ref); SAME(motion); SAME(pixels); SAME(er.mv);
#undef SAME
    if (presence(&a->er.cur_pic) != presence(&b->er.cur_pic) ||
        presence(&a->er.last_pic) != presence(&b->er.last_pic) ||
        presence(&a->er.next_pic) != presence(&b->er.next_pic)) die("picture lifetime", 0);
    if (a->flags != b->flags || a->frames[0].decode_error_flags != b->frames[0].decode_error_flags)
        die("decode error flags", 0);
    if (a->nalloc != b->nalloc || a->remaining || b->remaining)
        die("allocation and cleanup", 0);
    if (a->ntrace != b->ntrace) die("event count", b->ntrace);
    if (a->ntrace) compare_bytes("callback sequence", a->trace, b->trace, a->ntrace * sizeof(Event));
    for (size_t i = 0; i < a->ntrace; i++) {
        decodes += a->trace[i].kind == 'D';
        waits += a->trace[i].kind != 'D';
    }
}

static void init_faults(void)
{
    for (int fail = 0; fail <= 2; fail++) {
        for (int k = 0; k < 2; k++) {
            Fixture *r = &runs[k]; setup(r, 1);
            ERContext *s = &r->er;
            s->error_status_table = s->er_temp_buffer = NULL; s->sad = NULL;
            attempts = live = 0; fail_at = fail;
            const int rc = (k ? ff_er_init : stock_init)(s);
            if (rc != (fail ? AVERROR(ENOMEM) : 0) || !!s->error_status_table != (fail != 1) ||
                !!s->er_temp_buffer != (fail == 0) || !!s->sad != (fail == 0) ||
                live != (fail == 0 ? 2 : fail == 2)) die("init ownership", fail);
            if (s->error_status_table) for (int i = 0; i < s->mb_stride * s->mb_height; i++)
                if (s->error_status_table[i]) die("uncleared map", i);
            test_free(&s->error_status_table); test_free(&s->er_temp_buffer);
            if (live) die("init cleanup", fail);
        }
        checks++;
    }
}

typedef void (*Slice)(ERContext *, int, int, int, int, int);
typedef struct Row { ERContext *s; Slice run; int y; atomic_int *ready; } Row;

static void *add_row(void *opaque)
{
    Row *r = opaque;
    atomic_fetch_add(r->ready, 1);
    while (atomic_load(r->ready) != r->s->mb_height) sched_yield();
    r->run(r->s, 0, r->y, -1, r->y + 1, ER_MB_END);
    return NULL;
}

static void slices(void)
{
    static const int regions[][5] = {
        { -2, 0, 2, 0, ER_AC_END }, { 3, 0, -1, 1, ER_DC_END | ER_MV_END },
        { 0, 1, 4, 1, ER_MB_END }, { 4, 3, 1, 2, ER_MB_ERROR }, { 1, 2, 5, 2, ER_AC_ERROR },
        { 0, 0, -3, -2, ER_MB_END }, { 0, 3, 30, 30, ER_MB_END },
    };
    for (int mode = 0; mode < 6; mode++) {
        trial = 10 + mode;
        for (int k = 0; k < 2; k++) {
            Fixture *r = &runs[k]; setup(r, 1);
            if (mode == 0) r->av.error_concealment = 0;
            if (mode == 1) r->av.hwaccel = (const AVHWAccel *)r;
            if (mode == 2) r->er.cur_pic.f = NULL;
            if (mode == 3) r->er.cur_pic.field_picture = 1;
            if (mode == 4) r->av.skip_top = 2;
            (k ? ff_er_frame_start : stock_start)(&r->er);
        }
        compare(0);
        for (size_t j = 0; j < sizeof(regions) / sizeof(*regions); j++) {
            const int *v = regions[j];
            for (int k = 0; k < 2; k++)
                (k ? ff_er_add_slice : stock_slice)(&runs[k].er, v[0], v[1], v[2], v[3], v[4]);
            compare(0);
        }
        checks++;
    }
    trial = 20;
    for (int k = 0; k < 2; k++) {
        Fixture *r = &runs[k]; setup(r, 0); r->av.active_thread_type = FF_THREAD_SLICE;
        (k ? ff_er_frame_start : stock_start)(&r->er);
        pthread_t threads[H]; Row args[H]; atomic_int ready;
        atomic_init(&ready, 0);
        for (int y = 0; y < H; y++) {
            args[y] = (Row){ &r->er, k ? ff_er_add_slice : stock_slice, y, &ready };
            if (pthread_create(&threads[y], NULL, add_row, &args[y])) die("pthread_create", y);
        }
        for (int y = 0; y < H; y++) if (pthread_join(threads[y], NULL)) die("pthread_join", y);
        if (atomic_load(&r->er.error_count) || r->er.error_occurred) die("parallel disjoint rows", k);
    }
    compare(0); checks++;
}

static void frame(int seed, int mode, int fail)
{
    trial = 10000 + 100 * seed + 10 * mode + fail;
    for (int k = 0; k < 2; k++) {
        Fixture *r = active = &runs[k]; setup(r, seed);
        ERContext *s = &r->er;
        (k ? ff_er_frame_start : stock_start)(s);
        for (int y = 0; y < s->mb_height; y++) {
            int first = y % 3, last = s->mb_width - 1 - y % 2;
            (k ? ff_er_add_slice : stock_slice)(s, first, y, last, y,
                (seed + y) % 4 ? ER_MB_END : ER_MV_END | ER_DC_END | ER_AC_ERROR);
        }
        switch (mode) {
        case 1: s->cur_pic.field_picture = 1; break;
        case 2: s->avctx->lowres = 1; break;
        case 3: s->cur_pic.f = NULL; break;
        case 4: s->avctx->skip_top = 1; atomic_store(&s->error_count, 3 * s->mb_width); break;
        case 5:
            r->av.codec_id = AV_CODEC_ID_MPEG2VIDEO; r->av.height = 16 * 5;
            atomic_store(&s->error_count, 3 * s->mb_width);
            memset(r->status + (s->mb_height - 1) * s->mb_stride, 0x7f, s->mb_width);
            break;
        case 6:
            s->cur_pic.motion_val[0] = NULL; r->av.codec_id = AV_CODEC_ID_MPEG4;
            r->frames[2].width++; break;
        case 7:
            r->frames[0].pict_type = AV_PICTURE_TYPE_B; r->av.codec_id = AV_CODEC_ID_MPEG4;
            s->pp_time = 11; s->pb_time = 3; break;
        case 8:
            r->frames[0].pict_type = AV_PICTURE_TYPE_B;
            r->frames[1].width++; r->frames[2].format++; break;
        case 9: s->mbskip_table = s->mbintra_table = NULL; break;
        }
        attempts = live = 0; fail_at = fail;
        (k ? ff_er_frame_end : stock_end)(s, seed & 1 ? &r->flags : NULL);
        r->nalloc = attempts; r->remaining = live;
        for (int l = 0; l < 2; l++)
            if (s->ref_index[l] || s->motion_val_base[l]) die("temporary motion ownership", l);
        if (mode == 6 && fail && fail <= 4 && (!s->cur_pic.f || r->ntrace || !r->er.last_pic.f ||
            r->flags != FF_DECODE_ERROR_INVALID_BITSTREAM || s->cur_pic.ref_index[0] ||
            s->cur_pic.motion_val[0])) die("partial motion allocation", fail);
    }
    compare(1); checks++;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    init_faults(); slices();
    for (int seed = 0; seed < 18; seed++) {
        for (int mode = 0; mode <= 9; mode++) frame(seed, mode, 0);
        if (seed < 3) for (int fail = 1; fail <= 10; fail++) frame(seed, 6, fail);
    }
    printf("%d public ER cases matched stock, %llu decode callbacks and %llu progress waits\n",
           checks, decodes, waits);
    for (int k = 0; k < 2; k++) free(runs[k].trace);
    return 0;
}
