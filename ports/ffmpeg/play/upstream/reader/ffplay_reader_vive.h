/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg 8.1.1 fftools/ffplay.c. Copyright (c) 2003 Fabrice Bellard. */
#include "libavutil/intfloat.h"
#include "libavutil/avassert.h"
#include <vive_ffplay_reader.h>
#include <ffplay_reader_abi.h>

typedef struct FFplayTrack {
    AVStream **stream;
    int *index;
    PacketQueue *queue;
    Decoder *decoder;
    FrameQueue *frames;
} FFplayTrack;

typedef struct FFplayReader {
    VideoState *is;
    AVFormatContext *ic;
    AVPacket *pkt;
    SDL_mutex *wait;
    int selected[AVMEDIA_TYPE_NB];
    AVDictionary **opts;
    FFplayTrack tracks[3];
} FFplayReader;

static FFplayReader *ffplay_reader(uint64_t frame) { return (FFplayReader *)(uintptr_t)frame; }

#include "ffplay_reader_select.h"
#include "ffplay_reader_packets.h"
#include "ffplay_reader_loop.h"

bool ffplay_reader_unpublished(uint64_t job)
{
    FFplayReader *r = ffplay_reader(job);
    return r->ic && !r->is->ic;
}

bool ffplay_reader_close_input(uint64_t job)
{
    avformat_close_input(&ffplay_reader(job)->ic);
    return true;
}

bool ffplay_reader_free_packet(uint64_t job)
{
    av_packet_free(&ffplay_reader(job)->pkt);
    return true;
}

bool ffplay_reader_quit(uint64_t job)
{
    SDL_Event event;
    event.type = FF_QUIT_EVENT;
    event.user.data1 = ffplay_reader(job)->is;
    SDL_PushEvent(&event);
    return true;
}

bool ffplay_reader_destroy_wait(uint64_t job)
{
    SDL_DestroyMutex(ffplay_reader(job)->wait);
    return true;
}

static int read_thread(void *arg)
{
    VideoState *is = arg;
    FFplayReader reader = { .is = is, .tracks = {
        { &is->video_st, &is->video_stream, &is->videoq, &is->viddec, &is->pictq },
        { &is->audio_st, &is->audio_stream, &is->audioq, &is->auddec, &is->sampq },
        { &is->subtitle_st, &is->subtitle_stream, &is->subtitleq, &is->subdec, &is->subpq },
    } };
    av_assert0(vive_play_reader_run((uintptr_t)&reader, (int64_t)AVERROR_EOF));
    return 0;
}
