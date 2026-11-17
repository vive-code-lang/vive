/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/refstruct.h"

typedef struct Event { uint64_t op, value; } Event;
typedef struct History {
    Event events[160];
    unsigned n, allocations, fail_at;
    int status, bs_w, bs_h, layer_retained, vps_retained;
} History;
static History *history;

static void event(int op, size_t value)
{
    history->events[history->n++] = (Event){ op, value };
}

static void *alloc_field(int kind, size_t n, size_t size)
{
    event(kind, n * size);
    unsigned i = ++history->allocations;
    return i == history->fail_at ? NULL : (void *)(uintptr_t)(64 + i);
}

static void drop(void *slot, int kind)
{
    void *ptr;
    memcpy(&ptr, slot, sizeof(ptr));
    uintptr_t id = (uintptr_t)ptr;
    event(kind, id < 512 ? id : 512);
    ptr = NULL;
    memcpy(slot, &ptr, sizeof(ptr));
}

#define av_calloc(n, size) alloc_field(1, n, size)
#define av_malloc_array(n, size) alloc_field(2, n, size)
#define av_mallocz(size) alloc_field(1, 1, size)
#define av_freep(ptr) drop(ptr, 4)
#define av_refstruct_pool_alloc(n, flags) alloc_field(3, 1, n)
#define av_refstruct_pool_uninit(ptr) drop(ptr, 5)
#define av_refstruct_unref(ptr) drop(ptr, 6)
#define av_refstruct_ref_c(ptr) (ptr)
#define ff_hevc_pred_init(ptr, bits) event(7, bits)
#define ff_hevc_dsp_init(ptr, bits) event(8, bits)
#define ff_videodsp_init(ptr, bits) event(9, bits)

#define pic_arrays_free stock_free
#define pic_arrays_init stock_allocate
#define set_sps stock_set
#include "stock_arrays.inc"
#undef pic_arrays_free
#undef pic_arrays_init
#undef set_sps
#include "hevc_arrays_adapter.h"

static void exercise(History *out, unsigned which, int checked)
{
    HEVCContext *s = calloc(1, sizeof(*s));
    HEVCSPS sps = { 0 };
    HEVCVPS vps = { 0 };
    sps.vps = &vps;
    sps.width = 33 + 2 * which;
    sps.height = 19 + 3 * which;
    sps.log2_min_cb_size = 3 + (which % 3);
    sps.ctb_width = (sps.width + 63) / 64;
    sps.ctb_height = (sps.height + 63) / 64;
    sps.min_cb_width = sps.width / 8;
    sps.min_cb_height = sps.height / 8;
    sps.min_pu_width = (sps.width + 3) / 4;
    sps.min_pu_height = (sps.height + 3) / 4;
    sps.min_tb_width = sps.width / 4;
    sps.min_tb_height = sps.height / 4;
    sps.chroma_format_idc = which & 3;
    sps.sao_enabled = (which >> 2) & 1;
    sps.bit_depth = which & 8 ? 10 : 8;
    sps.pixel_shift = sps.bit_depth > 8;
    sps.hshift[1] = sps.hshift[2] = sps.chroma_format_idc < 3;
    sps.vshift[1] = sps.vshift[2] = sps.chroma_format_idc == 1;
    HEVCLayerContext *l = &s->layers[0];
    s->vps = &vps;
    l->sps = &sps;
    const HEVCSPS *target = which == 16 ? NULL : &sps;
    history = out;
    out->status = checked ? hevc_surface_set_sps(s, l, target) : stock_set(s, l, target);
    out->bs_w = l->bs_width;
    out->bs_h = l->bs_height;
    out->layer_retained = l->sps == &sps;
    out->vps_retained = s->vps == &vps;
    if (checked)
        pic_arrays_free(l);
    else
        stock_free(l);
    free(s);
}

int main(void)
{
    for (unsigned layout = 0; layout <= 16; layout++)
        for (unsigned fail = 0; fail <= 20; fail++) {
            History stock = { .fail_at = fail }, surface = { .fail_at = fail };
            exercise(&stock, layout, 0);
            exercise(&surface, layout, 1);
            if (memcmp(&stock, &surface, sizeof(stock))) {
                fprintf(stderr, "layout %u, allocation %u: %d/%d, %u/%u events\n",
                        layout, fail, stock.status, surface.status, stock.n, surface.n);
                return 1;
            }
        }
    puts("357 picture-store and allocation-failure histories matched stock");
    return 0;
}
