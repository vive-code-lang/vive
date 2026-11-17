/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Differential using the real FFmpeg context, queue storage and callback ABI. */
#include "libavcodec/threadframe.h"
#include "libavcodec/threadprogress.h"
#include "libavcodec/error_resilience.h"

static void test_frame_wait(const ThreadFrame *, int, int);
static void test_progress_wait(const ThreadProgress *, int);
#define ff_thread_await_progress test_frame_wait
#define ff_thread_progress_await test_progress_wait
#define guess_mv stock_guess
#define is_intra_more_likely stock_intra
#include "libavcodec/error_resilience.c"
#undef guess_mv
#undef is_intra_more_likely
#include "motion_adapter.h"
#undef ff_thread_await_progress
#undef ff_thread_progress_await

enum { W = 8, H = 7, S = W + 3, CELL = S * H, PITCH = W * 16 + 9,
       MV = (W * 4 + 4) * (H * 4 + 1), CALLS = W * H * (10 * 9 + 4) };

typedef struct Event { int type, x, y, ref, direction, vx, vy; } Event;
typedef struct Fixture {
    ERContext ctx;
    AVCodecContext codec;
    AVFrame frame, last, next;
    ThreadFrame thread_frame;
    ThreadProgress progress;
    int mapping[CELL], mutations, tied, used;
    uint32_t types[CELL];
    uint8_t errors[CELL];
    _Alignas(int) uint8_t tmp[CELL * (4 * sizeof(int) + 1)];
    int16_t cur_mv[MV][2], prev_mv[MV][2];
    int8_t cur_ref[4 * CELL], prev_ref[4 * CELL];
    uint8_t luma[PITCH * H * 16], previous[PITCH * H * 16];
    Event trace[CALLS];
} Fixture;

static Fixture rigs[2], *active;

static void test_frame_wait(const ThreadFrame *f, int row, int field)
{
    active->trace[active->used++] = (Event){ .type = 'F', .y = row, .x = field };
}

static void test_progress_wait(const ThreadProgress *p, int row)
{
    active->trace[active->used++] = (Event){ .type = 'P', .y = row };
}

static int test_sad(MPVEncContext *unused, const uint8_t *a, const uint8_t *b,
                    ptrdiff_t stride, int h)
{
    int score = 0;
    for (int y = 0; y < h; y++) {
        for (int x = 0; x < 16; x++)
            score += FFABS((int)a[x] - b[x]);
        a += stride;
        b += stride;
    }
    active->trace[active->used++] = (Event){ .type = 'S', .vx = score };
    return score;
}

static void reconstruct(void *opaque, int ref, int dir, int type, int (*mv)[2][4][2],
                        int x, int y, int intra, int skipped)
{
    Fixture *f = opaque;
    int vx = (*mv)[0][0][0], vy = (*mv)[0][0][1];
    f->trace[f->used++] = (Event){ type, x, y, ref, dir, vx, vy };
    ptrdiff_t pitch = f->frame.linesize[0];
    uint8_t *p = f->frame.data[0] + 16 * (x + y * pitch);
    int prediction = f->tied ? 5 : 3 * vx + 7 * vy + ref;
    for (int j = 0; j < 16; j++, p += pitch)
        for (int i = 0; i < 16; i++)
            p[i] = prediction + i * 9 + j * 13 + x * 11 + y * 17;
    if (f->mutations && (f->used % 5) == 4)
        (*mv)[0][0][0] += 65536;
}

static unsigned state;
static unsigned draw(unsigned bound)
{
    state = state * 1664525 + 1013904223;
    return (state >> 8) % bound;
}

static void init(Fixture *f, unsigned trial)
{
    state = 37 + trial * 991;
    memset(f, 0, sizeof(*f));
    ERContext *s = &f->ctx;
    s->avctx = &f->codec;
    f->codec.codec_id = trial & 1 ? AV_CODEC_ID_H264 : AV_CODEC_ID_MPEG2VIDEO;
    f->codec.error_concealment = trial % 11 && trial % 9 ? FF_EC_GUESS_MVS : 0;
    if (trial % 17 == 0)
        f->codec.error_concealment |= FF_EC_FAVOR_INTER;
    f->mutations = trial % 13 == 0;
    f->tied = trial % 4 == 0;
    s->quarter_sample = 1;
    s->mb_width = 1 + draw(W);
    s->mb_height = 1 + draw(H);
    s->mb_stride = s->mb_width + draw(4);
    s->b8_stride = s->mb_width * 2 + 1;
    s->mb_num = s->mb_width * s->mb_height;
    s->mb_index2xy = f->mapping;
    s->cur_pic.mb_type = f->types;
    s->error_status_table = f->errors;
    s->er_temp_buffer = f->tmp;
    s->decode_mb = reconstruct;
    s->sad = test_sad;
    s->opaque = f;
    s->cur_pic.f = &f->frame;
    s->last_pic.f = &f->last;
    s->next_pic.f = trial % 3 ? &f->next : NULL;
    s->cur_pic.motion_val[0] = f->cur_mv;
    s->last_pic.motion_val[0] = trial % 5 ? f->prev_mv : NULL;
    s->cur_pic.ref_index[0] = f->cur_ref;
    s->last_pic.ref_index[0] = f->prev_ref;
    s->last_pic.tf = trial % 3 ? &f->thread_frame : NULL;
    s->last_pic.progress = &f->progress;
    f->frame.pict_type = trial % 3 == 1 ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
    int reversed = trial % 5 == 1, off = reversed ? PITCH * (H * 16 - 1) : 0;
    f->frame.data[0] = f->luma + off;
    f->last.data[0] = trial % 9 ? f->previous + off : NULL;
    f->next.data[0] = trial % 4 ? f->previous + off : NULL;
    f->frame.linesize[0] = reversed ? -PITCH : PITCH;
    f->last.linesize[0] = f->next.linesize[0] = f->frame.linesize[0];
    f->frame.height = s->mb_height * 16;
    f->last.height = trial % 7 ? f->frame.height : 1 + draw(f->frame.height);
    f->next.height = trial % 6 ? f->frame.height : 1 + draw(f->frame.height);
    for (int i = 0; i < s->mb_num; i++) {
        int j = trial % 8 ? i : s->mb_num - i - 1;
        f->mapping[i] = j % s->mb_width + j / s->mb_width * s->mb_stride;
    }
    for (int i = 0; i < CELL; i++) {
        f->types[i] = draw(9) ? 0x1000 : 1 << draw(3);
        f->errors[i] = trial % 7 ? draw(16) : 12;
    }
    for (unsigned i = 0; i < sizeof(f->tmp); i++)
        f->tmp[i] = draw(256);
    for (int i = 0; i < MV; i++)
        for (int axis = 0; axis < 2; axis++) {
            f->cur_mv[i][axis] = (int16_t)draw(65536);
            f->prev_mv[i][axis] = (int16_t)draw(65536);
        }
    for (int i = 0; i < 4 * CELL; i++) {
        f->cur_ref[i] = trial % 3 ? 1 : (int)draw(5) - 1;
        f->prev_ref[i] = trial % 3 ? 1 : (int)draw(5) - 1;
    }
    for (unsigned i = 0; i < sizeof(f->luma); i++) {
        f->luma[i] = draw(256);
        f->previous[i] = draw(256);
    }
}

int main(void)
{
    unsigned long reconstructed = 0, waits = 0;
    unsigned spatial = 0;
    for (unsigned trial = 0; trial < 1200; trial++) {
        int choice[2];
        for (int i = 0; i < 2; i++) {
            active = &rigs[i];
            init(active, trial);
            choice[i] = (i ? is_intra_more_likely : stock_intra)(&active->ctx);
            (i ? guess_mv : stock_guess)(&active->ctx);
        }
        const Fixture *a = &rigs[0], *b = &rigs[1];
        if (choice[0] != choice[1] || a->used != b->used ||
            memcmp(a->trace, b->trace, a->used * sizeof(Event)) ||
            memcmp(a->cur_mv, b->cur_mv, sizeof(a->cur_mv)) ||
            memcmp(a->cur_ref, b->cur_ref, sizeof(a->cur_ref)) ||
            memcmp(a->ctx.mv, b->ctx.mv, sizeof(a->ctx.mv)) ||
            memcmp(a->luma, b->luma, sizeof(a->luma)) || memcmp(a->tmp,b->tmp,sizeof(a->tmp))) {
            fprintf(stderr, "trial %u: stock %d/%d, Surface %d/%d\n",
                    trial, choice[0], a->used, choice[1], b->used);
            return 1;
        }
        spatial += choice[0];
        for (int i = 0; i < a->used; i++) {
            reconstructed += a->trace[i].type == MV_TYPE_16X16;
            waits += a->trace[i].type == 'P' || a->trace[i].type == 'F';
        }
    }
    printf("1200 motion searches: %lu reconstructed blocks, %lu waits, %u intra choices matched stock\n",
           reconstructed, waits, spatial);
    return 0;
}
