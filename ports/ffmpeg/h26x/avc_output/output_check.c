/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/internal.h"
#include "libavcodec/h264_slice.c"
#include <avc_output_adapter.h>
#include <stdio.h>

static uint32_t rng;

static uint32_t sample(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return rng;
}

enum { PICTURES = H264_MAX_DPB_FRAMES + 2 };

typedef struct Reorder {
    int next, next_poc, stream_recovery, delay, reset;
    int queue[PICTURES], pocs[H264_MAX_DPB_FRAMES];
    int picture[PICTURES][4];
} Reorder;

static Reorder reorder(unsigned k, int checked)
{
    static H264Context h;
    static AVCodecContext c;
    static AVFrame frames[PICTURES];
    static SPS s;
    memset(&h, 0, sizeof(h));
    memset(&c, 0, sizeof(c));
    rng = k + 195612;
    h.avctx = &c;
    h.ps.sps = &s;
    h.mmco_reset = k % 11 == 0;
    h.frame_recovered = k % 4;
    h.next_outputed_poc = (int)(sample() % 300) - 150;
    h.next_output_pic = &h.DPB[PICTURES-1];
    c.has_b_frames = (int)(sample() % 16);
    if (k % 13 == 0)
        c.has_b_frames = 0;
    c.strict_std_compliance = k % 5 == 0 ? FF_COMPLIANCE_STRICT : FF_COMPLIANCE_NORMAL;
    c.flags = k & 1 ? AV_CODEC_FLAG_OUTPUT_CORRUPT : 0;
    c.flags2 = k & 2 ? AV_CODEC_FLAG2_SHOW_ALL : 0;
    c.frame_num = k % 4;
    s.bitstream_restriction_flag = k % 3 == 0;
    s.num_reorder_frames = sample() % 17;
    int len = sample() % (H264_MAX_DPB_FRAMES+1);
    for (int i = 0; i < PICTURES; i++) {
        frames[i].pict_type = (sample() & 1) ? AV_PICTURE_TYPE_B : AV_PICTURE_TYPE_P;
        frames[i].flags = (sample() % 10 == 0) ? AV_FRAME_FLAG_KEY : 0;
        h.DPB[i].f = &frames[i];
        h.DPB[i].poc = (int)(sample() % 300) - 150;
        h.DPB[i].mmco_reset = sample() % 17 == 0;
        h.DPB[i].recovered = sample() % 4;
        h.DPB[i].reference = i < len ? (DELAYED_PIC_REF | (sample() % 4)) : sample() % 4;
        if (i < len)
            h.delayed_pic[i] = h.DPB + i;
    }
    h.cur_pic_ptr = &h.DPB[len];
    for (int i = 0; i < H264_MAX_DPB_FRAMES; i++)
        h.last_pocs[i] = k % 4 == 0 ? INT_MIN : (int)(k % 3 ? i * 8 - 64 : sample() % 100 - 50);
    if (k % 23 == 0)
        h.cur_pic_ptr->poc = INT_MAX;
    if (k % 31 == 0)
        h.cur_pic_ptr->poc = INT_MIN;
    if ((checked ? avc_output_select_frame(&h) : h264_select_output_frame(&h)) != 0)
        abort();
    Reorder state = { .next = h.next_output_pic ? h.next_output_pic - h.DPB : -1,
                      .next_poc = h.next_outputed_poc, .stream_recovery = h.frame_recovered,
                      .delay = c.has_b_frames, .reset = h.mmco_reset };
    memcpy(state.pocs, h.last_pocs, sizeof(state.pocs));
    for (int i = 0; i < PICTURES; i++) {
        state.queue[i] = h.delayed_pic[i] ? h.delayed_pic[i] - h.DPB : -1;
        state.picture[i][0] = h.DPB[i].mmco_reset;
        state.picture[i][1] = h.DPB[i].reference;
        state.picture[i][2] = frames[i].flags;
        state.picture[i][3] = h.DPB[i].recovered;
    }
    return state;
}

typedef struct Properties {
    int status, flags, repeat, previous, sides;
    H264SEIPictureTiming timing;
    uint32_t tc[4];
    char timecode[AV_TIMECODE_STR_SIZE];
} Properties;

static Properties properties(AVCodecContext *c, unsigned k, int checked)
{
    static H264Context h;
    static SPS s;
    memset(&h, 0, sizeof(h));
    memset(&s, 0, sizeof(s));
    rng = k + 15821;
    h.avctx = c;
    h.ps.sps = &s;
    h.cur_pic_ptr = &h.DPB[0];
    AVFrame *f = h.cur_pic_ptr->f = av_frame_alloc();
    h.cur_pic_ptr->field_poc[0] = (int)(sample() % 9) - 4;
    h.cur_pic_ptr->field_poc[1] = k % 3 ? h.cur_pic_ptr->field_poc[0] : (int)(sample() % 9) - 4;
    h.cur_pic_ptr->poc = sample();
    h.poc_offset = sample() % 65536;
    h.mb_aff_frame = k & 1;
    h.picture_structure = 1 + k % 3;
    h.prev_interlaced_frame = k % 7 == 0;
    f->flags = k % 16;
    f->repeat_pict = 45;
    c->err_recognition = k & 1 ? AV_EF_EXPLODE : 0;
    c->framerate = k & 2 ? (AVRational){30000,1001} : (AVRational){25,1};
    H264SEIPictureTiming *timing = &h.sei.picture_timing;
    timing->present = k % 4 != 0;
    s.pic_struct_present_flag = k % 3 != 0;
    s.bit_depth_luma = s.bit_depth_chroma = 8;
    for (int i = 0; i < sizeof(timing->payload); i++)
        timing->payload[i] = sample();
    timing->payload[0] = (timing->payload[0] & 15) | ((k % 16) << 4);
    timing->payload_size_bytes = k % 7 ? sizeof(timing->payload) : 1;
    timing->timecode_cnt = k % 4;
    for (int i = 0; i < 3; i++) {
        timing->timecode[i].hours = sample() % 24;
        timing->timecode[i].minutes = sample() % 60;
        timing->timecode[i].seconds = sample() % 60;
        timing->timecode[i].frame = sample() % 25;
        timing->timecode[i].dropframe = k % 3 == 0;
    }
    if (k % 17 == 0)
        av_max_alloc(8);
    int rc = checked ? avc_output_frame_props(&h) : h264_export_frame_props(&h);
    av_max_alloc(SIZE_MAX);
    Properties out = { .status = rc, .flags = f->flags, .repeat = f->repeat_pict,
                       .previous = h.prev_interlaced_frame, .sides = f->nb_side_data, .timing = *timing };
    const AVFrameSideData *sd = av_frame_get_side_data(f, AV_FRAME_DATA_S12M_TIMECODE);
    if (sd) {
        const uint32_t *words = (const uint32_t *)sd->data;
        if (words[0] > 3)
            abort();
        memcpy(out.tc, words, (words[0]+1)*sizeof(*words));
    }
    const AVDictionaryEntry *meta = av_dict_get(f->metadata, "timecode", NULL, 0);
    if (meta)
        snprintf(out.timecode, sizeof(out.timecode), "%s", meta->value);
    av_frame_free(&f);
    return out;
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_H264);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    av_log_set_level(AV_LOG_QUIET);
    c->thread_count = 1;
    if (avcodec_open2(c, codec, NULL) < 0)
        abort();
    for (unsigned k = 0; k < 12000; k++) {
        Reorder a = reorder(k, 0), b = reorder(k, 1);
        if (memcmp(&a, &b, sizeof(a))) {
            fprintf(stderr, "display-queue mismatch %u\n", k);
            return 1;
        }
    }
    for (unsigned k = 0; k < 3072; k++) {
        Properties a = properties(c, k, 0), b = properties(c, k, 1);
        if (memcmp(&a, &b, sizeof(a))) {
            fprintf(stderr, "frame-properties mismatch %u\n", k);
            return 1;
        }
    }
    avcodec_free_context(&c);
    puts("12000 complete display queues and 3072 frame metadata/SEI/timecode transitions matched");
}
