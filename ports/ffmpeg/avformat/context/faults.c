/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include "libavformat/avformat.h"
#include "libavcodec/avcodec.h"
#include "libavutil/iamf.h"

static int fail_at, calls, contexts_freed;
static int refuse(void) { return fail_at && ++calls == fail_at; }
void *__real_av_mallocz(size_t);
void *__real_av_realloc_array(void *, size_t, size_t);
AVPacket *__real_av_packet_alloc(void);
AVCodecParameters *__real_avcodec_parameters_alloc(void);
AVCodecContext *__real_avcodec_alloc_context3(const AVCodec *);
AVIAMFAudioElement *__real_av_iamf_audio_element_alloc(void);
AVIAMFMixPresentation *__real_av_iamf_mix_presentation_alloc(void);
void __real_avformat_free_context(AVFormatContext *);
void *__wrap_av_mallocz(size_t size) { return refuse() ? NULL : __real_av_mallocz(size); }
void *__wrap_av_realloc_array(void *p, size_t n, size_t z) { return refuse() ? NULL : __real_av_realloc_array(p,n,z); }
AVPacket *__wrap_av_packet_alloc(void) { return refuse() ? NULL : __real_av_packet_alloc(); }
AVCodecParameters *__wrap_avcodec_parameters_alloc(void) { return refuse() ? NULL : __real_avcodec_parameters_alloc(); }
AVCodecContext *__wrap_avcodec_alloc_context3(const AVCodec *c) { return refuse() ? NULL : __real_avcodec_alloc_context3(c); }
AVIAMFAudioElement *__wrap_av_iamf_audio_element_alloc(void) { return refuse() ? NULL : __real_av_iamf_audio_element_alloc(); }
AVIAMFMixPresentation *__wrap_av_iamf_mix_presentation_alloc(void) { return refuse() ? NULL : __real_av_iamf_mix_presentation_alloc(); }
void __wrap_avformat_free_context(AVFormatContext *s) { ++contexts_freed; __real_avformat_free_context(s); }

static int retry_group(AVFormatContext *s, enum AVStreamGroupParamsType type, int at)
{
    AVStreamGroup *first = avformat_stream_group_create(s, type, NULL);
    if (!first) return 0;
    first->id = 37;

    calls = 0;
    fail_at = at;
    AVStreamGroup *next = avformat_stream_group_create(s, type, NULL);
    fail_at = 0;
    if (!next) {
        if (s->nb_stream_groups != 1 || s->stream_groups[0] != first || first->id != 37)
            return 0;
        next = avformat_stream_group_create(s, type, NULL);
    }
    return next && next->index == 1 && s->nb_stream_groups == 2 &&
           s->stream_groups[0] == first && first->id == 37 && s->stream_groups[1] == next;
}

int main(int argc, char **argv)
{
    const int one = argc > 2 ? atoi(argv[1]) : -1;
    const int at = argc > 2 ? atoi(argv[2]) : -1;
    setvbuf(stdout, NULL, _IONBF, 0);
    av_log_set_level(AV_LOG_QUIET);
    for (int kind = 0; kind <= 7; ++kind) {
        for (int n = 1; n <= 12; ++n) {
            if (one >= 0 && (kind != one || n != at)) continue;
            AVFormatContext *s = NULL;
            if (kind) {
                s = avformat_alloc_context();
                if (!s) return 1;
                if (kind == 2) s->iformat = av_find_input_format("wav");
            }
            calls = contexts_freed = 0;
            fail_at = n;
            int success;
            if (!kind) {
                s = avformat_alloc_context();
                success = !!s;
            } else if (kind <= 2) {
                success = !!avformat_new_stream(s, NULL);
            } else {
                success = !!avformat_stream_group_create(s, kind - 3, NULL);
            }
            fail_at = 0;
            printf("%d %d %d %d %d %u %u\n",kind,n,success,calls,contexts_freed,
                   s ? s->nb_streams : 0, s ? s->nb_stream_groups : 0);
            if (kind > 3 && !success && !retry_group(s, kind - 3, n))
                return 2;
            avformat_free_context(s);
        }
    }
    return 0;
}
