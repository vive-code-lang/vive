/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct RV40Edge {
    RV40Span span;
    ptrdiff_t step, advance;
} RV40Edge;

static RV40Edge rv40_edge(ptrdiff_t pitch, int horizontal, int before, int after)
{
    int n = before + 1 + after;
    if (horizontal)
        return (RV40Edge){ rv40_span(pitch, 4, n, 0, before), pitch, 1 };
    return (RV40Edge){ rv40_span(pitch, n, 4, before, 0), 1, pitch };
}

static int rv40_strength(const uint8_t *src, ptrdiff_t pitch, int horizontal, int beta, int beta2,
                         int boundary, int *filter_p, int *filter_q)
{
    uint64_t p, q, strong;
    RV40Edge e = rv40_edge(pitch, horizontal, boundary ? 3 : 2, boundary ? 2 : 1);
    av_assert0(vive_rv40_edge_strength(src + e.span.low, e.span.size, -e.span.low, e.step, e.advance,
                                      beta, beta2, boundary, &p, &q, &strong));
    *filter_p = p;
    *filter_q = q;
    return strong;
}

static void rv40_weak(uint8_t *src, ptrdiff_t pitch, int horizontal, int p1, int q1,
                      int alpha, int beta, int lim, int lq1, int lp1)
{
    RV40Edge e = rv40_edge(pitch, horizontal, 3, 2);
    av_assert0(vive_rv40_edge_weak(src + e.span.low, e.span.size, -e.span.low, e.step, e.advance,
                                  p1, q1, alpha, beta, lim, lq1, lp1));
}

static void rv40_strong(uint8_t *src, ptrdiff_t pitch, int horizontal, int alpha, int lim,
                        int dmode, int chroma)
{
    RV40Edge e = rv40_edge(pitch, horizontal, 4, 3);
    av_assert0(vive_rv40_edge_strong(src + e.span.low, e.span.size, -e.span.low, e.step, e.advance,
                                    alpha, lim, dmode, chroma));
}

#define RV40_EDGE(D,H) \
    static int rv40_strength_##D(uint8_t *s, ptrdiff_t p, int b, int b2, int e, int *lp, int *lq) \
    { return rv40_strength(s, p, H, b, b2, e, lp, lq); } \
    static void rv40_weak_##D(uint8_t *s, ptrdiff_t p, int lp, int lq, int a, int b, int lim, int lq1, int lp1) \
    { rv40_weak(s, p, H, lp, lq, a, b, lim, lq1, lp1); } \
    static void rv40_strong_##D(uint8_t *s, ptrdiff_t p, int a, int lim, int d, int c) \
    { rv40_strong(s, p, H, a, lim, d, c); }
RV40_EDGE(h,1)
RV40_EDGE(v,0)
#undef RV40_EDGE

static void rv40_install_filter(RV34DSPContext *c)
{
    c->rv40_loop_filter_strength[0] = rv40_strength_h;
    c->rv40_loop_filter_strength[1] = rv40_strength_v;
    c->rv40_weak_loop_filter[0] = rv40_weak_h;
    c->rv40_weak_loop_filter[1] = rv40_weak_v;
    c->rv40_strong_loop_filter[0] = rv40_strong_h;
    c->rv40_strong_loop_filter[1] = rv40_strong_v;
}
