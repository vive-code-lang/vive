/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Write the same row-pool, lifting-window, DSP and decoded samples on each implementation. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/internal.h"
#include "libavutil/cpu.h"
#include "libavutil/emms.h"
#include "libavutil/mem.h"
#include "libavcodec/me_cmp.h"
#include "libavcodec/snow_dwt.h"

enum { W = 64, H = 49, MAX_ROWS = 2 * H, CELLS = (W + 7) * H + 8 };
static void *allocations[MAX_ROWS + 2];
static int attempted, released, fault, calls;
static void emit(int value) { fwrite(&value, sizeof(value), 1, stdout); }
static int identity(const void *p)
{
    if (!p) return -1;
    for (int i = 0; i < attempted; i++) if (allocations[i] == p) return i;
    abort();
}
static void *allocate(size_t n, size_t width, int clear)
{
    int i = attempted++;
    emit(clear); emit(n); emit(width);
    return allocations[i] = fault == i + 1 ? NULL :
                            clear ? av_calloc(n, width) : av_malloc_array(n, width);
}
static void release(void *slot)
{
    void *p;
    memcpy(&p, slot, sizeof(p));
    emit(identity(p));
    if (p) released++;
    av_freep(slot);
}
#define av_calloc(n, w) allocate(n, w, 1)
#define av_malloc_array(n, w) allocate(n, w, 0)
#define av_freep release
#include "libavcodec/snow_dwt.c"

static SnowDWTContext implementations;
static void horizontal_trace(IDWTELEM *row, IDWTELEM *tmp, int width)
{
    emit('H'); emit(width); emit(identity(row)); calls++;
    implementations.horizontal_compose97i(row,tmp,width);
}
static void vertical_trace(IDWTELEM *a, IDWTELEM *b, IDWTELEM *c, IDWTELEM *d,
                           IDWTELEM *e, IDWTELEM *f, int width)
{
    IDWTELEM *rows[] = {a,b,c,d,e,f};
    emit('V'); emit(width); calls++;
    for (int i = 0; i < 6; i++) emit(identity(rows[i]));
    implementations.vertical_compose97i(a,b,c,d,e,f,width);
}
static void pool_state(const slice_buffer *s)
{
    emit(s->line_count); emit(s->line_width); emit(s->data_count); emit(s->data_stack_top);
    emit(!!s->base_buffer); emit(!!s->line); emit(!!s->data_stack);
    if (s->line) for (int i = 0; i < s->line_count; i++) emit(identity(s->line[i]));
    if (s->data_stack) for (int i = 0; i < s->data_count; i++) emit(identity(s->data_stack[i]));
}
static void pool_trials(void)
{
    int16_t base[8] = {0};
    for (fault = 0; fault <= 8; fault++) {
        slice_buffer s = {.data_stack_top = 97};
        attempted = released = 0;
        int status = ff_slice_buffer_init(&s,14,6,19,base);
        if (status != (fault ? AVERROR(ENOMEM) : 0)) abort();
        pool_state(&s);
        if (!fault) {
            const int requests[] = {4,6,4,1,-7,9,-5,0,5,-2,12};
            for (int i = 0; i < FF_ARRAY_ELEMS(requests); i++) {
                int y = requests[i];
                if (y < 0) ff_slice_buffer_release(&s,-y-1);
                else emit(identity(ff_slice_buffer_load_line(&s,y)));
                pool_state(&s);
            }
            ff_slice_buffer_flush(&s);
            pool_state(&s);
        }
        ff_slice_buffer_destroy(&s);
        if (released != attempted - !!fault) abort();
        pool_state(&s);
    }
    fault = 0;
}
static uint32_t rng = 0x3287683;
static uint32_t draw(void) { rng ^= rng << 13; rng ^= rng >> 17; return rng ^= rng << 5; }
static void inverse(unsigned trial)
{
    static int16_t image[CELLS], temp[W+4];
    int w = 2 + draw() % (W-1), h = 2 + draw() % (H-1), stride = w + draw()%8, origin = 4;
    int kind = (trial >> 1) & 1, step = 1 + (trial & 1), max = 0;
    while (FFMIN(w,h) >> (max+1)) max++;
    int levels = trial % 3 ? max : draw() % (max+1);
    if (trial % 37 == 0) kind = 2;
    if (trial & 4) { origin += (h-1)*stride; stride = -stride; }
    for (int i = 0; i < CELLS; i++) image[i] = (int16_t)draw();
    for (int i = 0; i < W+4; i++) temp[i] = (int16_t)draw();
    ff_spatial_idwt(image + origin,temp,w,h,stride,kind,levels);
    fwrite(image,sizeof(image),1,stdout); fwrite(temp,sizeof(temp),1,stdout);

    slice_buffer pool = {0};
    DWTCompose states[MAX_DECOMPOSITIONS] = {0};
    SnowDWTContext dsp = implementations;
    dsp.horizontal_compose97i = horizontal_trace; dsp.vertical_compose97i = vertical_trace;
    attempted = released = 0;
    if (ff_slice_buffer_init(&pool,h*step,h*step,w+3,image)) abort();
    for (int i = 2; i < attempted; i++) {
        int16_t *row = allocations[i];
        for (int x = 0; x < w+3; x++) row[x] = (int16_t)draw();
    }
    ff_spatial_idwt_buffered_init(states,&pool,w,h,step,kind,levels);
    const int targets[] = {-3,0,1,5,5,3,h/2,h+3};
    for (int j = -1; j < (int)FF_ARRAY_ELEMS(targets); j++) {
        if (j >= 0) ff_spatial_idwt_buffered_slice(&dsp,states,&pool,temp,w,h,step,kind,levels,targets[j]);
        pool_state(&pool);
        for (int i = 0; i < levels; i++) {
            emit(states[i].y); emit(identity(states[i].b0)); emit(identity(states[i].b1));
            emit(identity(states[i].b2)); emit(identity(states[i].b3));
        }
        for (int i = 2; i < attempted; i++) fwrite(allocations[i],sizeof(*temp),w+3,stdout);
        fwrite(temp,sizeof(temp),1,stdout);
    }
    ff_slice_buffer_destroy(&pool);
    if (released != attempted) abort();
}
int main(void)
{
    int native_flags = av_get_cpu_flags();
    av_force_cpu_flags(0);
    ff_dwt_init(&implementations);
    SnowDWTContext portable = implementations;
    pool_trials();
    for (unsigned i = 0; i < 384; i++) inverse(i);
    fprintf(stderr, "9 pool allocation/reuse cases, 384 full and buffered inverse transforms, %d DSP callbacks", calls);
    av_force_cpu_flags(native_flags);
    ff_dwt_init(&implementations);
    if (implementations.horizontal_compose97i != portable.horizontal_compose97i ||
        implementations.vertical_compose97i != portable.vertical_compose97i) {
        calls = 0;
        for (unsigned i = 0; i < 384; i++) {
            inverse(i);
            emms_c();
        }
        fprintf(stderr, ", 384 native inverses with %d DSP callbacks", calls);
    }
    fputc('\n', stderr);
    return ferror(stdout) != 0;
}
