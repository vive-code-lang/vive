/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/h264dec.c"
#include "output_adapter.h"

enum { PICTURES = 4, WIDTH = 32, HEIGHT = 32 };
static H264Context h;
static AVCodecContext codec;
static H264Picture pics[PICTURES];
static AVFrame *frames[PICTURES][2], *dst;
static PPS pps;
static int8_t qscale[PICTURES][8];
static atomic_int errors[PICTURES];
static unsigned seed;

static unsigned next(void) { return (seed = 1664525 * seed + 1013904223) >> 8; }

static void prepare(unsigned input)
{
    seed = input;
    memset(&h, 0, sizeof(h)); memset(pics, 0, sizeof(pics));
    h.avctx = &codec;
    codec.flags = (next() & 1) ? AV_CODEC_FLAG_OUTPUT_CORRUPT : 0;
    codec.flags2 = (next() & 1) ? AV_CODEC_FLAG2_SHOW_ALL : 0;
    codec.export_side_data = (next() & 3) << 2;
    h.skip_gray = (int)(next() % 3) - 1;
    h.non_gray = next() & 1;
    h.first_field = next() & 1;
    h.cur_pic_ptr = &pics[next() % PICTURES];
    h.frame_recovered = next() & 3;
    h.sei.common.frame_packing.arrangement_type = next() % 7;
    h.sei.common.frame_packing.arrangement_cancel_flag = (int)(next() % 3) - 1;
    h.sei.common.frame_packing.content_interpretation_type = 1 + next() % 2;
    pps.init_qp = 12 + next() % 20;
    pps.chroma_qp_index_offset[0] = -3; pps.chroma_qp_index_offset[1] = 5;
    for (int i = 0; i < PICTURES; i++) {
        H264Picture *p = &pics[i];
        p->f = frames[i][0]; p->f_grain = frames[i][1]; p->pps = &pps;
        p->reference = next() % 8; p->recovered = next() % 3; p->mmco_reset = !(next() % 5);
        p->poc = (int)(next() % 13) - 6; p->gray = next() & 1;
        p->needs_fg = next() & 1; p->sei_recovery_frame_cnt = (int)(next() % 3) - 1;
        p->field_poc[0] = next() % 5 ? 1 : INT_MAX; p->field_poc[1] = next() % 4 ? 2 : INT_MAX;
        p->mb_width = WIDTH / 16; p->mb_height = HEIGHT / 16; p->mb_stride = 3;
        p->qscale_table = qscale[i];
        atomic_store(&errors[i], 1 << i);
        p->decode_error_flags = (next() & 1) ? &errors[i] : NULL;
        for (unsigned q = 0; q < sizeof(qscale[i]); q++)
            qscale[i][q] = (int8_t)next();
        for (int f = 0; f < 2; f++) {
            AVFrame *a = frames[i][f];
            a->flags = next() % 4 == 0 ? AV_FRAME_FLAG_KEY : 0;
            a->decode_error_flags = next() & 3;
            a->pts = input * 10 + i * 2 + f;
            for (int plane = 0; plane < 3; plane++) {
                int width = WIDTH >> !!plane, height = HEIGHT >> !!plane;
                for (int y = 0; y < height; y++) {
                    uint8_t *row = a->data[plane] + y * a->linesize[plane];
                    for (int x = 0; x < width; x++)
                        row[x] = input + i + f + plane + y * 11 + x;
                }
            }
        }
        h.delayed_pic[i] = p;
    }
}

typedef struct FrameResult {
    int ret, got, identity, key, flags, film, qp, chroma[4], block[4][5];
    int recovered, refs[PICTURES], recovery[PICTURES], queue[PICTURES];
    int64_t pts;
    char stereo[32];
    uint8_t data[WIDTH * HEIGHT * 3 / 2];
} FrameResult;

static void drain(FrameResult *o, int checked, int cap)
{
    int got = 0;
    av_frame_unref(dst);
    av_max_alloc(cap);
    if (checked) {
        AVCOutput j = { .h = &h, .dst = dst, .got = &got };
        uint64_t result;
        if (!vive_avc_drain_output((uintptr_t)&j, 17, (uint32_t)AVERROR(ENOMEM), &result))
            abort();
        o->ret = (int32_t)result;
    } else {
        o->ret = send_next_delayed_frame(&h, dst, &got, 17);
    }
    av_max_alloc(INT_MAX);
    o->got = got; o->recovered = h.frame_recovered;
    for (int i = 0; i < PICTURES; i++) {
        o->refs[i] = pics[i].reference; o->recovery[i] = pics[i].recovered;
        o->queue[i] = h.delayed_pic[i] ? 1 + (int)(h.delayed_pic[i] - pics) : 0;
    }
    if (!dst->buf[0])
        return;
    for (int i = 0; i < PICTURES; i++)
        for (int f = 0; f < 2; f++)
            if (dst->buf[0]->buffer == frames[i][f]->buf[0]->buffer)
                o->identity = 1 + 2 * i + f;
    o->key = dst->flags; o->flags = dst->decode_error_flags; o->pts = dst->pts;
    o->film = av_frame_get_side_data(dst, AV_FRAME_DATA_FILM_GRAIN_PARAMS) != NULL;
    const AVDictionaryEntry *e = av_dict_get(dst->metadata, "stereo_mode", NULL, 0);
    if (e)
        snprintf(o->stereo, sizeof(o->stereo), "%s", e->value);
    AVFrameSideData *sd = av_frame_get_side_data(dst, AV_FRAME_DATA_VIDEO_ENC_PARAMS);
    if (sd) {
        AVVideoEncParams *par = (AVVideoEncParams *)sd->data;
        if (par->nb_blocks != 4)
            abort();
        o->qp = par->qp;
        for (int i = 0; i < 4; i++) {
            AVVideoBlockParams *b = av_video_enc_params_block(par, i);
            o->chroma[i] = par->delta_qp[1 + i / 2][i & 1];
            int *v = o->block[i];
            v[0] = b->src_x; v[1] = b->src_y; v[2] = b->w; v[3] = b->h; v[4] = b->delta_qp;
        }
    }
    if (av_image_copy_to_buffer(o->data, sizeof(o->data), (const uint8_t * const *)dst->data,
                                dst->linesize, dst->format, dst->width, dst->height, 1) < 0)
        abort();
}

int main(void)
{
    unsigned accepted = 0, refused = 0;
    av_log_set_level(AV_LOG_QUIET);
    dst = av_frame_alloc();
    for (int i = 0; i < PICTURES; i++) {
        for (int g = 0; g < 2; g++) {
            AVFrame *f = frames[i][g] = av_frame_alloc();
            f->width = WIDTH; f->height = HEIGHT; f->format = AV_PIX_FMT_YUV420P;
            if (av_frame_get_buffer(f, 0) < 0 ||
                !av_frame_new_side_data(f, AV_FRAME_DATA_FILM_GRAIN_PARAMS, 4))
                return 1;
        }
    }
    for (unsigned i = 1; i <= 512; i++) {
        static const int limits[] = { INT_MAX, 1, 64, 256, 512, INT_MAX };
        FrameResult expected[PICTURES + 1] = { 0 }, actual[PICTURES + 1] = { 0 };
        for (int checked = 0; checked < 2; checked++) {
            prepare(i);
            for (int step = 0; step <= PICTURES; step++)
                drain((checked ? actual : expected) + step, checked, limits[(i + step) % FF_ARRAY_ELEMS(limits)]);
        }
        for (int step = 0; step <= PICTURES; step++) {
            if (memcmp(&expected[step], &actual[step], sizeof(FrameResult))) {
                fprintf(stderr, "drain %u step %d: stock %d/%d, Surface %d/%d\n", i, step,
                        expected[step].ret, expected[step].got, actual[step].ret, actual[step].got);
                return 1;
            }
            accepted += expected[step].got; refused += expected[step].ret < 0;
        }
    }
    for (int i = 0; i < PICTURES; i++)
        for (int g = 0; g < 2; g++)
            av_frame_free(&frames[i][g]);
    av_frame_free(&dst);
    printf("2560 output/drain transitions matched stock (%u emitted, %u allocation refusals)\n", accepted, refused);
    return 0;
}
