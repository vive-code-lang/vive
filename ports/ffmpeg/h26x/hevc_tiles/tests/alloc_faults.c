/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"

/* A distinct pattern identifies each allocation, even if its contents
 * remain untouched when another allocation in its group fails. */
static struct Allocation {
    void *ptr;
    size_t count, size;
    int released;
} calls[16];
static unsigned call_count, fail_at;

static void *take(size_t count, size_t size)
{
    struct Allocation *a = &calls[call_count++];
    a->count = count;
    a->size = size;
    if (call_count != fail_at) {
        a->ptr = av_malloc_array(count, size);
        if (!a->ptr)
            exit(1);
        memset(a->ptr, 0x41 + call_count, count * size);
    }
    return a->ptr;
}

static int allocation_id(const void *p)
{
    if (!p)
        return 0;
    for (unsigned i = 0; i < call_count; i++)
        if (calls[i].ptr == p)
            return i + 1;
    abort();
}

static void drop(void *field)
{
    void *p;
    memcpy(&p, field, sizeof(p));
    if (p) {
        struct Allocation *a = &calls[allocation_id(p) - 1];
        if (a->released)
            abort();
        a->released = 1;
    }
    av_freep(field);
}

/* The configured FFmpeg source supplies both setup and destruction. */
#define av_malloc_array take
#define av_freep drop
#include "libavcodec/hevc/ps.c"
#undef av_malloc_array
#undef av_freep

static void emit(int value)
{
    if (fwrite(&value, sizeof(value), 1, stdout) != 1)
        exit(1);
}

static unsigned sample(int uniform, int supplied, unsigned missing, int bits, int *status)
{
    HEVCPPS p = { .num_tile_columns = 3, .num_tile_rows = 2, .uniform_spacing_flag = uniform };
    HEVCSPS s = { .ctb_width = 8, .ctb_height = 5, .log2_ctb_size = bits + 2,
                  .log2_min_tb_size = 2, .tb_mask = (1 << bits) - 1 };
    static const unsigned cols[] = { 1, 4, 3 }, rows[] = { 3, 2 };
    memset(calls, 0, sizeof(calls));
    call_count = fail_at = 0;
    if (supplied & 1) {
        p.column_width = take(3, sizeof(*p.column_width));
        memcpy(p.column_width, cols, sizeof(cols));
    }
    if (supplied & 2) {
        p.row_height = take(2, sizeof(*p.row_height));
        memcpy(p.row_height, rows, sizeof(rows));
    }
    unsigned before = call_count;
    unsigned *initial_row = p.row_height;
    fail_at = missing ? before + missing : 0;
    *status = setup_pps(NULL, NULL, &p, &s);
    emit(*status);
    emit(call_count);
    for (unsigned i = 0; i < call_count; i++) {
        const struct Allocation *a = &calls[i];
        emit(a->count);
        emit(a->size);
        emit(!!a->ptr);
        if (a->ptr && fwrite(a->ptr, a->size, a->count, stdout) != a->count)
            exit(1);
    }
    const void *tables[] = { p.col_bd, p.row_bd, p.col_idxX, p.column_width,
                             p.row_height, p.ctb_addr_rs_to_ts, p.ctb_addr_ts_to_rs,
                             p.tile_id, p.min_tb_addr_zs_tab, p.tile_pos_rs };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(tables); i++)
        emit(allocation_id(tables[i]));
    emit(p.min_tb_addr_zs ? (int)(p.min_tb_addr_zs - p.min_tb_addr_zs_tab) : -1);

    /* Supplying only a row to uniform setup can replace that pointer.
     * That previous row remains with the fixture; the destructor sees the
     * arrays still owned by the PPS, including after a grouped failure. */
    unsigned *orphan = initial_row != p.row_height ? initial_row : NULL;
    hevc_pps_free((AVRefStructOpaque){0}, &p);
    for (unsigned i = 0; i < call_count; i++)
        emit(calls[i].released);
    drop(&orphan);
    for (unsigned i = 0; i < call_count; i++)
        if (calls[i].ptr && !calls[i].released)
            abort();
    return call_count - before;
}

int main(void)
{
    unsigned total = 0, faults = 0;
    for (int bits = 0; bits <= 4; bits += 2) {
        for (int uniform = 0; uniform <= 1; uniform++) {
            for (int supplied = uniform ? 0 : 3; supplied <= 3; supplied++) {
                int status;
                unsigned requests = sample(uniform, supplied, 0, bits, &status);
                if (status != (uniform && supplied == 1 ? AVERROR(ENOMEM) : 0))
                    return 1;
                total++;
                for (unsigned missing = 1; missing <= requests; missing++) {
                    sample(uniform, supplied, missing, bits, &status);
                    if (status != AVERROR(ENOMEM))
                        return 1;
                    faults++;
                    total++;
                }
            }
        }
    }
    fprintf(stderr, "%u tile histories, %u injected allocation failures\n", total, faults);
    return fflush(stdout) != 0;
}
