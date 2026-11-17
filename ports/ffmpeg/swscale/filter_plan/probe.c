/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Inspect the tables built by the ordinary public context initializer. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/opt.h"
#include "libavutil/pixdesc.h"
#include "libswscale/swscale_internal.h"

#if ARCH_X86_64 && CONFIG_LIBVIVE_SWSCALE
int probe_stock_filter_layout(SwsInternal *, int *, int, int16_t *, int);
#endif

static void word(int32_t n)
{
    fwrite(&n, sizeof(n), 1, stdout);
}

static void table(const int16_t *filter, const int32_t *pos, int width, int taps)
{
    if (!filter || !pos) {
        word(0);
        word(0);
        return;
    }
    word(width + 3);
    word(taps);
    fwrite(pos, sizeof(*pos), width + 3, stdout);
    fwrite(filter, sizeof(*filter), (width + 3) * (size_t)taps, stdout);
}

static void horizontal(SwsInternal *c, const int16_t *filter, const int32_t *pos, int width, int taps)
{
#if ARCH_X86_64 && CONFIG_LIBVIVE_SWSCALE
    /* Checked workers consume row-major tap groups. Project a copy into
     * the stock worker's selected layout before comparing table bytes. */
    if (filter && pos) {
        int *locations = av_memdup(pos, (size_t)(width + 3) * sizeof(*pos));
        int16_t *weights = av_memdup(filter, (size_t)(width + 3) * taps * sizeof(*filter));
        if (!locations || !weights ||
            probe_stock_filter_layout(c, locations, taps, weights, width) < 0)
            abort();
        table(weights, locations, width, taps);
        av_free(locations);
        av_free(weights);
        return;
    }
#endif
    table(filter, pos, width, taps);
}

static void tables(SwsContext *ctx)
{
    if (!ctx) {
        word(0);
        return;
    }
    word(1);
    SwsInternal *c = sws_internal(ctx);
    horizontal(c, c->hLumFilter, c->hLumFilterPos, c->opts.dst_w, c->hLumFilterSize);
    horizontal(c, c->hChrFilter, c->hChrFilterPos, c->chrDstW, c->hChrFilterSize);
    table(c->vLumFilter, c->vLumFilterPos, c->opts.dst_h, c->vLumFilterSize);
    table(c->vChrFilter, c->vChrFilterPos, c->chrDstH, c->vChrFilterSize);
    for (int i = 0; i < 3; i++)
        tables(c->cascaded_context[i]);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    char sf[48], df[48];
    int sw, sh, dw, dh, flags, vectors, phase;
    double a, b, coeff[] = {-0.125, 0.375, 0.5, 0.25};
    double negative[] = {0.25, -0.875, -0.375}, zero[] = {0.0, 0.0, 0.0};
    SwsVector normal = { coeff, 4 }, neg = { negative, 3 }, nul = { zero, 3 };
    while (scanf("%47s %47s%d%d%d%d%d%lf%lf%d%d", sf, df, &sw, &sh, &dw, &dh, &flags,
                 &a, &b, &vectors, &phase) == 11) {
        SwsContext *ctx = sws_alloc_context();
        if (!ctx) abort();
        ctx->src_format = av_get_pix_fmt(sf);
        ctx->dst_format = av_get_pix_fmt(df);
        ctx->src_w = sw; ctx->src_h = sh; ctx->dst_w = dw; ctx->dst_h = dh;
        ctx->flags = flags; ctx->threads = 1;
        ctx->scaler_params[0] = a; ctx->scaler_params[1] = b;
        if (phase) {
            av_opt_set_int(ctx, "src_h_chr_pos", phase, 0);
            av_opt_set_int(ctx, "dst_v_chr_pos", 256 - phase, 0);
        }
        SwsVector *v = vectors == 3 ? &neg : vectors == 4 ? &nul : &normal;
        SwsFilter sv = {v, v, v, v}, dv = {&normal, &normal, &normal, &normal};
        int ret = sws_init_context(ctx, vectors && vectors != 2 ? &sv : NULL,
                                  vectors == 2 || vectors == 3 ? &dv : NULL);
        word(ret);
        if (ret >= 0)
            tables(ctx);
        sws_freeContext(ctx);
        fflush(stdout);
    }
    return 0;
}
