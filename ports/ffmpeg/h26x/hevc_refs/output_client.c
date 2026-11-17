/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include "libavcodec/hevc/hevcdec.h"
#include "libavutil/container_fifo.h"
#include "libavutil/mem.h"

typedef struct OutputTrace {
    unsigned writes, fail_at;
} OutputTrace;

static void *new_entry(void *trace) { return av_malloc(1); }
static void reset_entry(void *trace, void *entry) {}
static void free_entry(void *trace, void *entry) { av_free(entry); }

static int submit(void *opaque, void *entry, void *source, unsigned flags)
{
    OutputTrace *trace = opaque;
    const AVFrame *frame = source;
    printf(" %" PRId64 "/%d/%" PRId64 "/%u", frame->pts, frame->flags, frame->pkt_dts, flags);
    return ++trace->writes == trace->fail_at ? AVERROR(ENOMEM) : 0;
}

static uint32_t next(uint32_t *s)
{
    return *s = *s * 1664525U + 1013904223U;
}

int main(void)
{
    HEVCContext *s = av_mallocz(sizeof(*s));
    AVFrame *planes[2][32][2];
    if (!s)
        return 1;
    for (unsigned l = 0; l < 2; l++)
        for (unsigned i = 0; i < 32; i++)
            for (unsigned g = 0; g < 2; g++) {
                planes[l][i][g] = av_frame_alloc();
                if (!planes[l][i][g])
                    return 1;
                planes[l][i][g]->pts = 100 * l + 2 * i + g;
            }
    for (unsigned n = 0; n < 512; n++) {
        uint32_t seed = n + 1;
        OutputTrace trace = { .fail_at = n % 7 == 0 ? 1 + n % 3 : 0 };
        unsigned decode = n % 4, display = n / 4 % 4, discard = n % 9 == 0;
        unsigned reorder = n / 16 % 7, buffering = n / 4 % 8;
        s->pkt_dts = -12340 + n;
        s->output_fifo = av_container_fifo_alloc(&trace, new_entry, reset_entry, free_entry, submit, 0);
        if (!s->output_fifo)
            return 1;
        for (unsigned l = 0; l < 2; l++)
            for (unsigned i = 0; i < 32; i++) {
                HEVCFrame *f = &s->layers[l].DPB[i];
                uint32_t r = next(&seed);
                f->f = planes[l][i][0];
                f->frame_grain = planes[l][i][1];
                f->f->flags = f->frame_grain->flags = 0;
                f->flags = i < 8 ? HEVC_FRAME_FLAG_SHORT_REF : 0;
                if (i < 8 && (r & 0x1000))
                    f->flags |= HEVC_FRAME_FLAG_OUTPUT;
                if (i < 8 && (r & 0x2000))
                    f->flags |= HEVC_FRAME_FLAG_CORRUPT;
                f->needs_fg = !!(r & 0x0100);
                f->poc = (int)((r >> 16) % 5) - 2;
                f->base_layer_frame = l && (r & 0x8000) ? (int)i : -1;
            }
        printf("%u", n);
        int ret = ff_hevc_output_frames(s, decode, display, reorder, buffering, discard);
        printf(" -> %d", ret);
        for (unsigned l = 0; l < 2; l++) {
            unsigned pending = 0;
            for (unsigned i = 0; i < 8; i++)
                pending |= !!(s->layers[l].DPB[i].flags & HEVC_FRAME_FLAG_OUTPUT) << i;
            printf(" %u", pending);
        }
        printf("\n");
        av_container_fifo_free(&s->output_fifo);
    }
    for (unsigned l = 0; l < 2; l++)
        for (unsigned i = 0; i < 32; i++)
            for (unsigned g = 0; g < 2; g++)
                av_frame_free(&planes[l][i][g]);
    av_free(s);
    return ferror(stdout);
}
