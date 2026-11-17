/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"

static int refuse_ref;
static int test_frame_ref(AVFrame *dst, const AVFrame *src)
{
    return refuse_ref ? AVERROR(EAGAIN) : av_frame_ref(dst, src);
}
#define av_frame_ref test_frame_ref
#include "libavcodec/vvc/refs.c"
#undef av_frame_ref

static void pixels(AVFrame *f, int value)
{
    av_frame_unref(f);
    f->format = AV_PIX_FMT_GRAY8;
    f->width = f->height = 2;
    if (av_frame_get_buffer(f, 0) < 0 ||
        !av_frame_new_side_data(f, AV_FRAME_DATA_FILM_GRAIN_PARAMS, 16))
        exit(2);
    f->pts = value;
}

static void snapshot(const VVCFrameContext *fc, const VVCContext *s, int n, int result, const AVFrame *out)
{
    printf("%d %d %u %"PRId64" %d %d", n, result, s->seq_output, out->pts, out->flags,
           !!av_frame_get_side_data(out, AV_FRAME_DATA_FILM_GRAIN_PARAMS));
    for (int i = 0; i < 8; i++) {
        const VVCFrame *f = &fc->DPB[i];
        printf(" %u/%d/%d/%d", f->flags, !!f->frame->buf[0], f->frame->flags, f->needs_fg);
    }
    putchar('\n');
}

static void histories(void)
{
    static const int poc[] = { INT_MIN, -257, -1, 0, 1, 5, 5, INT_MAX };
    VVCContext *s = av_mallocz(sizeof(*s));
    VVCFrameContext *fc = av_mallocz(sizeof(*fc));
    VVCSPS *sps = av_mallocz(sizeof(*sps));
    VVCPPS pps = { 0 };
    H266RawSPS *raw = av_mallocz(sizeof(*raw));
    H266RawPictureHeader *ph = av_mallocz(sizeof(*ph));
    AVFrame *out = av_frame_alloc();
    s->avctx = avcodec_alloc_context3(NULL);
    fc->ps.ph.r = ph;
    fc->ps.sps = sps;
    fc->ps.pps = &pps;
    sps->r = raw;
    sps->max_pic_order_cnt_lsb = 256;
    sps->ctb_log2_size_y = 6;
    pps.ctb_width = 3;
    for (int i = 0; i < FF_ARRAY_ELEMS(fc->DPB); i++) {
        fc->DPB[i].frame = av_frame_alloc();
        fc->DPB[i].frame_grain = av_frame_alloc();
    }
    RefPicListTab *lists = av_calloc(12, sizeof(*lists));
    RefPicListTab *table[12];
    for (int i = 0; i < 12; i++)
        table[i] = &lists[i];
    VVCFrame grid = { .rpl_tab = table };
    for (int y = 0; y < 256; y += 13)
        for (int x = 0; x < 192; x += 11)
            printf("ctb %td\n", (const RefPicListTab *)ff_vvc_get_ref_list(fc, &grid, x, y) - lists);
    av_free(lists);
    for (int flags = 0; flags < 32; flags++) {
        for (int marker = 0; marker <= 4; marker += 2) {
            VVCFrame f = { .flags = flags };
            mark_ref(&f, marker);
            printf("mark %u\n", f.flags);
        }
    }
    for (int n = 0; n < 384; n++) {
        int seq = n & 1 ? 255 : 7;
        s->seq_decode = (seq + ((n >> 1) & 3)) & 255;
        s->seq_output = seq;
        s->avctx->export_side_data = n & 2 ? AV_CODEC_EXPORT_DATA_FILM_GRAIN : 0;
        fc->ps.ph.poc = poc[(n >> 2) & 7];
        raw->sps_dpb_params.dpb_max_num_reorder_pics[0] = (n >> 4) & 3;
        raw->sps_dpb_params.dpb_max_dec_pic_buffering_minus1[0] = (n >> 2) & 7;
        for (int i = 0; i < 8; i++) {
            VVCFrame *f = &fc->DPB[i];
            pixels(f->frame, i + 10);
            pixels(f->frame_grain, i + 1000);
            f->poc = poc[(i + (n >> 1)) & 7];
            f->sequence = (seq + ((n >> (i & 3)) & 1)) & 255;
            f->needs_fg = (n >> (i & 7)) & 1;
            f->flags = (n * 7 + i * 5 + 1) & 31;
        }
        fc->ref = n & 2 ? &fc->DPB[n % 8] : NULL;
        for (int i = 0; i < 8; i++) {
            int exact = (n + i) & 1;
            int target = exact ? poc[i] : ((uint32_t)poc[i] & 255);
            VVCFrame *hit = find_ref_idx(s, fc, target, exact);
            printf("find %d\n", hit ? (int)(hit - fc->DPB) : -1);
        }
        if (n & 4)
            ff_vvc_bump_frame(s, fc);
        refuse_ref = !!(n & 16);
        av_frame_unref(out);
        snapshot(fc, s, n, 0, out);
        for (int step = 0; step < 3; step++) {
            int rc = ff_vvc_output_frame(s, fc, out, !!(n & 8), !!(n & 32) || step == 2);
            snapshot(fc, s, n, rc, out);
            av_frame_unref(out);
        }
    }
    for (int i = 0; i < FF_ARRAY_ELEMS(fc->DPB); i++) {
        pixels(fc->DPB[i].frame, i);
        fc->DPB[i].sequence = s->seq_decode;
        fc->DPB[i].poc = i;
    }
    for (int i = 0; i <= FF_ARRAY_ELEMS(fc->DPB); i++) {
        AVFrame *result = NULL;
        fc->ps.ph.poc = i;
        int rc = ff_vvc_set_new_ref(s, fc, &result);
        printf("admit %d %d %d\n", i, rc, !!result);
    }
    for (int i = 0; i < FF_ARRAY_ELEMS(fc->DPB); i++) {
        av_frame_free(&fc->DPB[i].frame);
        av_frame_free(&fc->DPB[i].frame_grain);
    }
    av_frame_free(&out);
    avcodec_free_context(&s->avctx);
    av_free(fc); av_free(s); av_free(sps); av_free(raw); av_free(ph);
}

static int receive(AVCodecContext *av, AVFrame *f)
{
    int rc;
    while ((rc = avcodec_receive_frame(av, f)) >= 0) {
        printf("%d %d %d %d %d %zu %zu %zu %zu %"PRId64"\n", f->pict_type, f->flags,
               f->width, f->height, f->format, f->crop_left, f->crop_right,
               f->crop_top, f->crop_bottom, f->pts);
        av_frame_unref(f);
    }
    return rc;
}

static int decode(const char *path, int threads)
{
    AVFormatContext *fmt = NULL;
    AVCodecContext *av = avcodec_alloc_context3(avcodec_find_decoder(AV_CODEC_ID_VVC));
    AVPacket *pkt = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    av->thread_count = threads;
    av->apply_cropping = 0;
    int ret = avformat_open_input(&fmt, path, av_find_input_format("vvc"), NULL);
    if (ret >= 0)
        ret = avcodec_parameters_to_context(av, fmt->streams[0]->codecpar);
    if (ret >= 0)
        ret = avcodec_open2(av, NULL, NULL);
    while (ret >= 0 && av_read_frame(fmt, pkt) >= 0) {
        ret = avcodec_send_packet(av, pkt);
        av_packet_unref(pkt);
        if (ret >= 0) {
            ret = receive(av, f);
            if (ret == AVERROR(EAGAIN))
                ret = 0;
        }
    }
    if (ret >= 0 && avcodec_send_packet(av, NULL) >= 0)
        ret = receive(av, f);
    av_frame_free(&f); av_packet_free(&pkt); avcodec_free_context(&av); avformat_close_input(&fmt);
    return ret == AVERROR_EOF ? 0 : 1;
}

int main(int argc, char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    if (argc == 3)
        return decode(argv[1], atoi(argv[2]));
    histories();
    return 0;
}
