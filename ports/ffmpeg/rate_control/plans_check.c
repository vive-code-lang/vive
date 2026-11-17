/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the pinned planner's complete state, including partially written
 * pass logs and allocations retained for the caller after an error. */
#include <stdio.h>
#include "libavutil/internal.h"
#include "libavutil/mem.h"

static unsigned allocation, fail_at;
static void *plan_zero(size_t size)
{
    return ++allocation == fail_at ? NULL : av_mallocz(size);
}
static void *plan_array(size_t n, size_t size)
{
    return ++allocation == fail_at ? NULL : av_malloc_array(n, size);
}
#define av_mallocz plan_zero
#define av_malloc_array plan_array
#include "libavcodec/ratecontrol.c"
static int checked_open(MPVMainEncContext *m);
static void checked_close(RateControlContext *rcc);
#define ff_rate_control_init checked_open
#define ff_rate_control_uninit checked_close
#include "plans_adapter.h"
#undef ff_rate_control_init
#undef ff_rate_control_uninit
#undef av_mallocz
#undef av_malloc_array

static MPVMainEncContext models[2];
static AVCodecContext *codecs[2];
static char stats[2][80000];
static char diagnostics[2][8192];
static int side, logged;

static void record_log(void *ctx, int level, const char *fmt, va_list args)
{
    if (level > AV_LOG_DEBUG || logged >= (int)sizeof(diagnostics[side]) - 1)
        return;
    int available = sizeof(diagnostics[side]) - logged;
    int used = vsnprintf(diagnostics[side] + logged, available, fmt, args);
    if (used >= 0) logged += FFMIN(used, available - 1);
}

static int trial(int mode, int total, int fault)
{
    static char invalid[] = "!!!!";
    char source[sizeof(stats[0])] = {0};
    int pos = 0, status[2], calls[2];
    for (int i = 0; i < total; i++) {
        int row = total - 1 - i;
        char q[40];
        snprintf(q, sizeof(q), i & 1 ? "%a" : "%f", 156.25 + (i % 19));
        pos += snprintf(source + pos, sizeof(source) - pos,
                        "  in:%d out:%d type:%d q:%s itex:%d ptex:%d mv:%d misc:%d "
                        "fcode:3 bcode:1 mc-var:%d var:%d icount:2 hbits:7;\n",
                        row, i, i % 3 + 1, q, 290 + 13 * (i % 11), 75 + 3 * (i % 7),
                        37 + i % 5, 14, 41771 + i, 90376 + i);
    }
    if (mode == 3) memcpy(strstr(source + pos / 2, "ptex:"), "ptax:", 5);
    if (mode == 4) *strchr(source, ';') = 'X'; /* fewer records, leave later indices valid */
    for (side = 0; side < 2; side++) {
        memcpy(stats[side], source, pos + 1);
        memset(&models[side], 0, sizeof(models[side]));
        MPVMainEncContext *m = &models[side];
        AVCodecContext *a = codecs[side] = avcodec_alloc_context3(NULL);
        if (!a) return 1;
        m->s.c.avctx = a;
        m->s.c.mb_num = 99; m->s.c.mb_stride = 12; m->s.c.mb_height = 9;
        m->s.c.pict_type = mode & 1 ? AV_PICTURE_TYPE_I : AV_PICTURE_TYPE_P;
        m->s.c.codec_id = AV_CODEC_ID_MPEG4;
        m->lmin = FF_QP2LAMBDA; m->lmax = 31 * FF_QP2LAMBDA;
        m->max_b_frames = mode == 4 ? 3 : 2; m->gop_size = 12;
        m->bit_rate = mode == 5 ? 10 : mode == 6 ? 2000000000 : 23000;
        m->s.adaptive_quant = mode != 0;
        a->framerate = mode & 1 ? (AVRational){30000,1001} : (AVRational){0,1};
        a->time_base = (AVRational){1,25};
        a->qmin = 1; a->qmax = 31; a->qcompress = 0.5;
        a->qblur = mode == 9 ? 1.1f : mode % 3 == 0 ? 0.0f : mode % 3 == 1 ? 0.5f : 0.92f;
        a->i_quant_factor = -0.8f; a->b_quant_factor = 1.25f; a->b_quant_offset = 0.6f;
        a->max_qdiff = 4;
        a->rc_max_rate = mode % 3 ? m->bit_rate * 2 : 0;
        a->rc_min_rate = mode % 3 ? m->bit_rate / 2 : 0;
        a->rc_buffer_size = mode % 2 == 0 ? 0 : 167772;
        a->rc_initial_buffer_occupancy = mode == 1 ? 99875 : 0;
        m->rc_context.buffer_aggressivity = 1;
        m->rc_context.qsquish = 1.0f;
        if (mode >= 1 && mode <= 6) { a->flags |= AV_CODEC_FLAG_PASS2; a->stats_in = stats[side]; }
        if (mode == 7 || mode == 8) m->rc_context.initial_cplx = 10.99f;
        if (mode == 10) m->rc_context.rc_eq = invalid;
        allocation = 0;
        fail_at = fault;
        diagnostics[side][0] = 0; logged = 0;
        status[side] = side ? checked_open(m) : ff_rate_control_init(m);
        calls[side] = allocation;
    }
    RateControlContext snap[2];
    for (int i = 0; i < 2; i++) {
        snap[i] = models[i].rc_context;
        snap[i].entry = NULL; snap[i].rc_eq_eval = NULL; snap[i].rc_eq = NULL;
        snap[i].bits_tab = snap[i].cplx_tab = NULL;
    }
    RateControlContext *a = &models[0].rc_context, *b = &models[1].rc_context;
    int mismatch = status[0] != status[1] || calls[0] != calls[1] || memcmp(snap, snap + 1, sizeof(*snap)) ||
        !!a->entry != !!b->entry || !!a->rc_eq_eval != !!b->rc_eq_eval || !!a->cplx_tab != !!b->cplx_tab ||
        !!a->bits_tab != !!b->bits_tab || memcmp(stats[0],stats[1],pos + 1) || strcmp(diagnostics[0],diagnostics[1]) ||
        (a->entry && b->entry && a->num_entries == b->num_entries &&
         memcmp(a->entry,b->entry,a->num_entries*sizeof(*a->entry))) ||
        av_float2int(codecs[0]->rc_max_available_vbv_use) != av_float2int(codecs[1]->rc_max_available_vbv_use);
    if (mismatch) {
        fprintf(stderr,"planner mode=%d frames=%d fault=%d status=%d/%d allocations=%d/%d state=%d, entries=%d/%d\n%s\n%s\n",
                mode,total,fault,status[0],status[1],calls[0],calls[1],memcmp(snap,snap+1,sizeof(*snap)),
                a->num_entries,b->num_entries,diagnostics[0],diagnostics[1]);
        return 1;
    }
    ff_rate_control_uninit(a);
    checked_close(b);
    if (a->entry || b->entry || a->cplx_tab || b->cplx_tab || a->rc_eq_eval || b->rc_eq_eval) return 1;
    for (int i = 0; i < 2; i++) { codecs[i]->stats_in = NULL; avcodec_free_context(&codecs[i]); }
    return 0;
}

int main(void)
{
    av_log_set_callback(record_log);
    unsigned n = 0;
    for (int mode = 0; mode <= 10; mode++)
        for (int fault = 0; fault <= 4; fault++) {
            if (trial(mode,17,fault)) return 1;
            n++;
        }
    if (trial(2,327,0)) return 1;
    printf("%u complete rate-control plans matched across first and second pass, damaged statistics, allocation refusals, and a 327-picture blur window\n",n+1);
    return 0;
}
