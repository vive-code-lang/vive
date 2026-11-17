/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after the stock or checked fftools/ffmpeg_dec.c by check_state.py. */
#include <inttypes.h>
#include <stdio.h>

static void compare_audio(void)
{
    static const int rates[] = {48000, 44100, 96000, 47999, 32000, 44100, 44100};
    DecoderPriv dp = {.last_frame_pts = AV_NOPTS_VALUE, .last_frame_tb = {1,1},
                      .last_filter_in_rescale_delta = AV_NOPTS_VALUE};
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(rates); i++) {
        for (int j = 0; j < 4; j++) {
            AVFrame f = {.sample_rate = rates[i], .nb_samples = 127 + j, .time_base = {1, rates[i] * (j + 1)},
                         .pts = j % 2 ? (int64_t)i * 321056 + 97 * j : AV_NOPTS_VALUE};
            audio_ts_process(&dp, &f);
            printf("audio %u %d %"PRId64" %"PRId64" %d/%d %"PRId64" %"PRId64" %d/%d %"PRId64"\n",
                   i, j, f.pts, f.duration, f.time_base.num, f.time_base.den, dp.last_frame_pts,
                   dp.last_frame_duration_est, dp.last_frame_tb.num, dp.last_frame_tb.den,
                   dp.last_filter_in_rescale_delta);
        }
    }
}

static void compare_video(void)
{
    const int64_t times[] = {AV_NOPTS_VALUE, -19, -1, 0, 1, 11, 77};
    const int64_t durations[] = {-1, 0, 1, 4};
    AVCodecContext *codec = avcodec_alloc_context3(NULL);
    av_assert0(codec);
    for (int mode = 0; mode < 4; mode++) {
        DecoderPriv dp = {.dec_ctx = codec, .flags = mode << 1, .framerate_in = {7,2},
                          .last_frame_pts = AV_NOPTS_VALUE, .last_frame_tb = {1,10},
                          .hwaccel_pix_fmt = AV_PIX_FMT_NONE};
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(times); i++)
            for (unsigned j = 0; j < FF_ARRAY_ELEMS(durations); j++) {
                AVFrame f = {.format = AV_PIX_FMT_RGB24, .best_effort_timestamp = times[i],
                             .time_base = {1,30}, .duration = durations[j], .repeat_pict = j % 3};
                unsigned mask = 1;
                codec->framerate = j % 2 ? (AVRational){0,1} : (AVRational){30000,1001};
                if (i % 2) f.opaque = (void *)(uintptr_t)6;
                av_assert0(video_frame_process(&dp, &f, &mask) == 0);
                printf("video %d %u %u %"PRId64" %"PRId64" %d/%d %"PRId64" %u\n",
                       mode,i,j,f.pts,f.duration,f.time_base.num,f.time_base.den,dp.last_frame_duration_est,mask);
            }
    }
    avcodec_free_context(&codec);
}

static void compare_subtitles(void)
{
    uint8_t pixels[4] = {17, 18, 19, 20};
    uint8_t palette[AVPALETTE_SIZE] = {23, 24};
    char plain[] = "text", ass[] = "ass";
    AVSubtitleRect rect = {.type = SUBTITLE_BITMAP, .w = 2, .h = 2, .nb_colors = 2,
                           .data = {pixels, palette}, .linesize = {2}, .text = plain, .ass = ass};
    AVSubtitleRect *ptr = &rect;
    AVSubtitle src = {.format = 1, .pts = 4000000, .start_display_time = 10,
                      .end_display_time = 3000, .num_rects = 1, .rects = &ptr};
    AVSubtitle owned = {0}, refused = {.pts = 71};
    AVFrame *f = av_frame_alloc();
    DecoderPriv dp = {.flags = DECODER_FLAG_FIX_SUB_DURATION,
                      .sub_prev = {av_frame_alloc(), av_frame_alloc()}, .sub_heartbeat = av_frame_alloc()};
    av_assert0(f && dp.sub_prev[0] && dp.sub_prev[1] && dp.sub_heartbeat);

    av_assert0(copy_av_subtitle(&owned, &src) == 0);
    av_assert0(owned.pts == src.pts && owned.rects[0] != &rect);
    av_assert0(owned.rects[0]->text != rect.text && !strcmp(owned.rects[0]->text, rect.text));
    av_assert0(owned.rects[0]->ass != rect.ass && !strcmp(owned.rects[0]->ass, rect.ass));
    pixels[0] = 44;
    av_assert0(owned.rects[0]->data[0][0] == 17);
    av_assert0(!memcmp(owned.rects[0]->data[1], palette, sizeof(palette)));
    av_assert0(subtitle_wrap_frame(f, &owned, 0) == 0 && !owned.rects);
    av_assert0(process_subtitle(&dp, f) == 0 && !f->buf[0]);
    /* Equal PTS closes the previous subtitle with zero duration. */
    av_assert0(subtitle_wrap_frame(f, &src, 1) == 0);
    av_assert0(process_subtitle(&dp, f) == 0 && !f->buf[0]);
    av_assert0(((AVSubtitle *)dp.sub_prev[1]->buf[0]->data)->end_display_time == 0);
    av_assert0(fix_sub_duration_heartbeat(&dp, src.pts) == 0);
    av_assert0(((AVSubtitle *)dp.sub_prev[0]->buf[0]->data)->rects[0]->data[0][0] == 44);
    puts("subtitle deep-copy, moved payload, equal-PTS closure and stale heartbeat");

    av_max_alloc(1);
    av_assert0(copy_av_subtitle(&refused, &src) == AVERROR(ENOMEM) && !refused.rects && refused.pts == 71);
    av_max_alloc(INT_MAX);
    puts("subtitle allocation refusal preserves destination");

    av_frame_free(&dp.sub_prev[0]);
    av_frame_free(&dp.sub_prev[1]);
    av_frame_free(&dp.sub_heartbeat);
    av_frame_free(&f);
    avsubtitle_free(&owned);
}

int main(int argc, char **argv)
{
    if (argc == 2) {
        av_log_set_level(AV_LOG_ERROR);
        return !strcmp(argv[1], "views") ? multiview() : hardware();
    }
    av_log_set_level(AV_LOG_QUIET);
    compare_audio();
    compare_video();
    compare_subtitles();
    return 0;
}
