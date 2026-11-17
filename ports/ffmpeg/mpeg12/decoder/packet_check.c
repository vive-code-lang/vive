/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdarg.h>
#include <string.h>
#include "libavutil/motion_vector.h"
#include "libavcodec/mpeg12dec.c"

enum { FRAMES = 6 };

static int load(AVPacket **packets, const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    for (int i = 0; i < FRAMES; i++) {
        uint8_t len[4];
        if (fread(len, sizeof(len), 1, f) != 1) return -1;
        AVPacket *p = packets[i] = av_packet_alloc();
        if (av_new_packet(p, AV_RL32(len)) < 0 || fread(p->data, p->size, 1, f) != 1) return -1;
    }
    int end = fgetc(f);
    fclose(f);
    return end == EOF ? 0 : -1;
}

static int clean_buffer(AVCodecContext *c, AVFrame *f, int flags)
{
    int ret = avcodec_default_get_buffer2(c, f, flags);
    if (ret >= 0)
        for (int i = 0; i < AV_NUM_DATA_POINTERS && f->buf[i]; i++)
            memset(f->buf[i]->data, 0, f->buf[i]->size);
    return ret;
}

static void log_event(void *obj, int level, const char *fmt, va_list args)
{
    if (strstr(fmt, "%p")) return;
    fwrite(&level, sizeof(level), 1, stdout);
    vfprintf(stdout, fmt, args);
}

static void edit(AVPacket *p, int variant)
{
    int seen = 0;
    for (int i = 0; i + 10 < p->size; i++) {
        uint8_t *at = p->data + i;
        if (AV_RB24(at) != 1 || at[3] < 1 || at[3] > 175) continue;
        if (seen++ < (variant / 19) % 2) continue;
        switch (variant % 19) {
        case 0: return;
        case 1: at[4] &= 7; break;                  /* qscale zero */
        case 2: at[4] |= 7; at[5] = 255; break;     /* extra slice data */
        case 3: at[3] = 170; break;                 /* row below picture */
        case 4: at[5] = 0; at[6] = 8; break;        /* address escape */
        case 5: at[5] = 0; at[6] = 0; break;
        case 6: av_shrink_packet(p, i + 5); break;  /* partial macroblock */
        case 7: av_shrink_packet(p, i + 4); break;  /* empty slice */
        case 8: av_shrink_packet(p, i + 9); break;
        case 9: at[3] = 0; break;                   /* extra picture */
        case 10: at[3] = 0xb5; at[4] = 0x10; break;
        case 11: at[3] = 0xb3; break;
        case 12: at[3] = 0xb8; break;
        case 13: at[3] = 0xb5; at[4] = 0x80; break;
        case 14: at[3] = 0xb7; break;
        case 15: at[3] = 0xb2; break;
        case 16: at[3] = 0xaf; break;
        case 17: at[4] = 0xf8; at[5] = 0x80; break;
        case 18: memset(at + 4, 0xff, 5); break;
        }
        return;
    }
}

static int frames(AVCodecContext *c, AVFrame *f, int *vectors)
{
    int count = 0, ret;
    while ((ret = avcodec_receive_frame(c, f)) >= 0) {
        int fields[] = {f->width, f->height, f->format, f->flags, f->pict_type, f->repeat_pict};
        fwrite(fields, sizeof(fields), 1, stdout);
        for (int plane = 0; plane < 3 && f->data[plane]; plane++)
            for (int y = 0; y < AV_CEIL_RSHIFT(f->height, !!plane); y++)
                fwrite(f->data[plane] + y * f->linesize[plane], AV_CEIL_RSHIFT(f->width, !!plane), 1, stdout);
        const AVFrameSideData *side = av_frame_get_side_data(f, AV_FRAME_DATA_MOTION_VECTORS);
        int n = side ? side->size / sizeof(AVMotionVector) : 0;
        fwrite(&n, sizeof(n), 1, stdout);
        for (int i = 0; i < n; i++) {
            const AVMotionVector *v = (const AVMotionVector *)side->data + i;
            int vals[] = {v->source, v->w, v->h, v->src_x, v->src_y, v->dst_x, v->dst_y,
                          v->motion_x, v->motion_y, v->motion_scale};
            fwrite(vals, sizeof(vals), 1, stdout);
        }
        *vectors += n;
        av_frame_unref(f);
        count++;
    }
    fwrite(&ret, sizeof(ret), 1, stdout);
    return count;
}

int main(int argc, char **argv)
{
    const enum AVCodecID ids[] = { AV_CODEC_ID_MPEG1VIDEO, AV_CODEC_ID_MPEG2VIDEO };
    AVPacket *streams[2][FRAMES];
    if (argc != 3 || load(streams[0], argv[1]) || load(streams[1], argv[2])) return 1;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(log_event);
    int outputs = 0, vectors = 0, errors = 0;
    for (int k = 0; k < 152; k++) {
        int which = (k / 19) & 1;
        const AVCodec *codec = avcodec_find_decoder(ids[which]);
        AVCodecContext *c = avcodec_alloc_context3(codec);
        AVFrame *f = av_frame_alloc();
        c->thread_count = 1;
        c->get_buffer2 = clean_buffer;
        c->export_side_data = AV_CODEC_EXPORT_DATA_MVS;
        c->flags |= AV_CODEC_FLAG_BITEXACT;
        c->debug = FF_DEBUG_STARTCODE | FF_DEBUG_PICT_INFO;
        c->err_recognition = k & 1 ? AV_EF_EXPLODE | AV_EF_BITSTREAM : 0;
        c->lowres = (k / 5) % 4;
        c->skip_top = (k % 7) == 2; c->skip_bottom = (k % 11) == 9;
        c->skip_frame = k % 9 == 3 ? AVDISCARD_NONREF : k % 17 == 5 ? AVDISCARD_NONKEY : AVDISCARD_DEFAULT;
        if (avcodec_open2(c, codec, NULL) < 0) return 1;
        for (int i = 0; i <= FRAMES; i++) {
            AVPacket *p = i < FRAMES ? av_packet_clone(streams[which][i]) : NULL;
            if (p && i == (k / 7) % FRAMES) {
                if (av_packet_make_writable(p) < 0) return 1;
                edit(p, k);
            }
            int ret = avcodec_send_packet(c, p);
            fwrite(&ret, sizeof(ret), 1, stdout);
            errors += ret < 0;
            av_packet_free(&p);
            outputs += frames(c, f, &vectors);
            const Mpeg1Context *m = c->priv_data;
            const MPVContext *v = &m->slice.c;
            int state[] = {m->first_slice, m->sync, v->mb_x, v->mb_y, v->resync_mb_x, v->resync_mb_y,
                           v->qscale, v->v_edge_pos, v->picture_structure, v->progressive_frame, v->first_field};
            fwrite(state, sizeof(state), 1, stdout);
        }
        av_frame_free(&f); avcodec_free_context(&c);
    }
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < FRAMES; j++) av_packet_free(&streams[i][j]);
    fprintf(stderr, "152 packet histories: %d decoded frames, %d motion vectors and %d packet errors\n",
            outputs, vectors, errors);
    return !(outputs && vectors && errors);
}
