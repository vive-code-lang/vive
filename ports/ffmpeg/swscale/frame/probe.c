/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "../test_picture.h"
#include "libavutil/cpu.h"
#include "libavutil/log.h"
#include "libswscale/swscale_internal.h"

typedef struct Observations {
    int starts, lifetime_errors, submit_errors, overlap_errors, coverage_errors, premature_ready;
    int completed_inputs, incomplete_after_cover, accepted_outputs, refused_final;
    int misplaced_rows, invalid_accepted, setup_errors;
} Observations;

static SwsContext *context(enum AVPixelFormat fmt, int w, int h, int jobs)
{
    SwsContext *s = sws_alloc_context();
    if (!s) abort();
    s->src_w = s->dst_w = w;
    s->src_h = s->dst_h = h;
    s->src_format = s->dst_format = fmt;
    s->threads = jobs;
    s->flags = SWS_POINT | SWS_BITEXACT;
    if (sws_init_context(s, NULL, NULL) < 0) abort();
    return s;
}

/* Compare the registered ranges to a row bitmap, independent of their
 * insertion order and of the implementation's merging algorithm. */
static int same_cover(SwsContext *s, const uint8_t known[], unsigned h)
{
    RangeList *list = &sws_internal(s)->src_ranges;
    unsigned i = 0, at = 0;
    while (at < h) {
        if (!known[at]) { at++; continue; }
        unsigned lo = at++;
        while (at < h && known[at]) at++;
        if (i == list->nb_ranges || list->ranges[i].start != lo || list->ranges[i].len != at - lo)
            return 0;
        i++;
    }
    return i == list->nb_ranges;
}

static void ranges(Observations *o)
{
    const unsigned starts[][4] = {{0, 2, 4, 6}, {6, 4, 2, 0}, {0, 4, 6, 2}, {2, 6, 0, 4}};
    SwsContext *s = context(AV_PIX_FMT_GRAY8, 13, 8, 1);
    for (size_t scenario = 0; scenario < sizeof(starts)/sizeof(*starts); scenario++) {
        AVFrame *src = sws_test_picture(AV_PIX_FMT_GRAY8, 13, 8, 0, 0);
        AVFrame *dst = av_frame_alloc();
        uint8_t known[8] = {0};
        if (sws_frame_start(s, dst, src) < 0) abort();
        o->starts++;
        if (dst->width != 13 || dst->height != 8 || dst->format != AV_PIX_FMT_GRAY8 ||
            av_buffer_get_ref_count(src->buf[0]) != 2 || av_buffer_get_ref_count(dst->buf[0]) != 2)
            o->lifetime_errors++;
        if (sws_receive_slice(s, 0, 8) != AVERROR(EAGAIN)) o->premature_ready++;
        for (int i = 0; i < 4; i++) {
            unsigned y = starts[scenario][i];
            if (sws_send_slice(s, y, 2) < 0) o->submit_errors++;
            known[y] = known[y + 1] = 1;
            if (!same_cover(s, known, 8)) o->coverage_errors++;
            if (i == 0 && sws_send_slice(s, y + 1, 1) != AVERROR(EINVAL)) o->overlap_errors++;
            int ret = sws_receive_slice(s, 0, 8);
            if (i < 3) {
                if (ret != AVERROR(EAGAIN)) o->premature_ready++;
            } else {
                o->completed_inputs++;
                if (ret < 0) o->incomplete_after_cover++;
            }
        }
        sws_frame_end(s);
        if (av_buffer_get_ref_count(dst->buf[0]) != 1 || av_buffer_get_ref_count(src->buf[0]) != 1 ||
            sws_internal(s)->src_ranges.nb_ranges) o->lifetime_errors++;
        av_frame_free(&dst);
        av_frame_free(&src);
    }
    sws_freeContext(s);
}

static int image_region(const AVFrame *dst, const AVFrame *src, const AVFrame *blank, int written)
{
    const AVPixFmtDescriptor *desc = av_pix_fmt_desc_get(dst->format);
    int bad = 0;
    for (int p = 0; p < av_pix_fmt_count_planes(dst->format); p++) {
        int sub = p == 1 || p == 2 ? desc->log2_chroma_h : 0;
        int h = AV_CEIL_RSHIFT(dst->height, sub);
        int output = AV_CEIL_RSHIFT(written, sub);
        int n = av_image_get_linesize(dst->format, dst->width, p);
        for (int y = 0; y < h; y++) {
            const AVFrame *from = y < output ? src : blank;
            if (memcmp(dst->data[p] + (ptrdiff_t)y * dst->linesize[p],
                       from->data[p] + (ptrdiff_t)y * from->linesize[p], n)) bad++;
        }
    }
    return bad;
}

static void outputs(Observations *o, enum AVPixelFormat fmt, int h, int jobs, int flip)
{
    int w = 34;
    SwsContext *s = context(fmt, w, h, jobs);
    AVFrame *src = sws_test_picture(fmt, w, h, flip ? 5 : 0, 0);
    AVFrame *dst = sws_test_picture(fmt, w, h, flip ? 10 : 0, 1);
    AVFrame *blank = sws_test_picture(fmt, w, h, flip ? 10 : 0, 1);
    unsigned align = sws_receive_slice_alignment(s);
    unsigned cut = (h / 2 / align) * align;
    if (!cut || cut >= (unsigned)h) {
        fprintf(stderr, "cannot split %d rows at alignment %u with %d workers\n", h, align, jobs);
        exit(2);
    }
    if (sws_frame_start(s, dst, src) < 0 || sws_send_slice(s, 0, h) < 0) abort();
    o->starts++;
    if (align > 1 && sws_receive_slice(s, 1, cut) != AVERROR(EINVAL))
        o->invalid_accepted++;
    int ret = sws_receive_slice(s, 0, cut);
    if (ret >= 0) {
        o->accepted_outputs++;
        o->misplaced_rows += image_region(dst, src, blank, cut);
    } else o->setup_errors++;
    ret = sws_receive_slice(s, cut, h - cut);
    if (ret >= 0) {
        o->accepted_outputs++;
        o->misplaced_rows += image_region(dst, src, blank, h);
    } else o->refused_final++;
    sws_frame_end(s);
    av_frame_free(&blank);
    av_frame_free(&dst);
    av_frame_free(&src);
    sws_freeContext(s);
}

int main(int argc, char **argv)
{
    if (argc != 2) return 1;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    av_log_set_level(AV_LOG_QUIET);
    Observations o = {0};
    ranges(&o);
    const enum AVPixelFormat formats[] = {AV_PIX_FMT_GRAY8, AV_PIX_FMT_YUV420P,
                                          AV_PIX_FMT_YUVA420P, AV_PIX_FMT_YUV420P10LE};
    const int heights[] = {65, 66, 80};
    for (size_t i = 0; i < sizeof(formats)/sizeof(*formats); i++)
        for (size_t j = 0; j < sizeof(heights)/sizeof(*heights); j++)
            for (int threads = 1; threads <= 3; threads += 2)
                for (int flip = 0; flip <= 1; flip++)
                    outputs(&o, formats[i], heights[j], threads, flip);
    printf("{\"starts\":%d,\"lifetime_errors\":%d,\"submit_errors\":%d,\"overlap_errors\":%d,\"coverage_errors\":%d,"
           "\"premature_ready\":%d,\"completed_inputs\":%d,\"incomplete_after_cover\":%d,"
           "\"accepted_outputs\":%d,\"refused_final\":%d,\"misplaced_rows\":%d,"
           "\"invalid_accepted\":%d,\"setup_errors\":%d}\n",
           o.starts, o.lifetime_errors, o.submit_errors, o.overlap_errors, o.coverage_errors, o.premature_ready,
           o.completed_inputs, o.incomplete_after_cover, o.accepted_outputs, o.refused_final,
           o.misplaced_rows, o.invalid_accepted, o.setup_errors);
    return 0;
}
