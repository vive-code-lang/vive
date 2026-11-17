/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_audio_queue.h>

typedef struct AudioQueueCall {
    AudioFrameQueue *queue;
    int64_t *pts, *duration;
} AudioQueueCall;

bool ff_vive_aq_state(uint64_t job, uint64_t delay, uint64_t samples, uint64_t count)
{
    AudioFrameQueue *q = ((AudioQueueCall *)(uintptr_t)job)->queue;
    q->remaining_delay = delay;
    q->remaining_samples = samples;
    q->frame_count = count;
    return true;
}

bool ff_vive_aq_drop(uint64_t job)
{
    AudioFrameQueue *q = ((AudioQueueCall *)(uintptr_t)job)->queue;
    av_freep(&q->frames);
    memset(q, 0, sizeof(*q));
    return true;
}

bool ff_vive_aq_log(uint64_t job, uint64_t kind, uint64_t value)
{
    AVCodecContext *s = ((AudioQueueCall *)(uintptr_t)job)->queue->avctx;
    static const char *const messages[] = {
        "%d frames left in the queue on closing\n",
        "Queue input is backward in time\n",
        "Trying to remove %d samples, but the queue is empty\n",
        "Trying to remove %d more samples than there are in the queue\n",
    };
    av_log(s, kind == 3 ? AV_LOG_DEBUG : AV_LOG_WARNING, messages[kind], (int)value);
    return true;
}

bool ff_vive_aq_samples(uint64_t job, uint64_t timestamp, uint64_t *samples)
{
    AVCodecContext *s = ((AudioQueueCall *)(uintptr_t)job)->queue->avctx;
    *samples = av_rescale_q(timestamp, s->time_base, (AVRational){ 1, s->sample_rate });
    return true;
}

bool ff_vive_aq_output(uint64_t job, uint64_t field, uint64_t samples)
{
    AudioQueueCall *call = (AudioQueueCall *)(uintptr_t)job;
    int64_t *out = field ? call->duration : call->pts;
    if (out)
        *out = ff_samples_to_time_base(call->queue->avctx, samples);
    return true;
}

av_cold void ff_af_queue_init(AVCodecContext *s, AudioFrameQueue *q)
{
    AudioQueueCall call = { .queue = q };
    q->avctx = s;
    av_assert0(vive_audio_queue_open((uintptr_t)&call, s->initial_padding));
}

av_cold void ff_af_queue_close(AudioFrameQueue *q)
{
    AudioQueueCall call = { .queue = q };
    av_assert0(vive_audio_queue_close((uintptr_t)&call, q->frame_count));
}

int ff_af_queue_add(AudioFrameQueue *q, const AVFrame *frame)
{
    AudioQueueCall call = { .queue = q };
    size_t size = sizeof(AudioFrame) * (q->frame_count + 1);
    AudioFrame *frames = av_fast_realloc(q->frames, &q->frame_alloc, size);
    if (!frames)
        return AVERROR(ENOMEM);
    q->frames = frames;
    av_assert0(vive_audio_queue_append((uintptr_t)&call, (uint8_t *)frames, size,
                   sizeof(*frames), offsetof(AudioFrame, duration), HAVE_BIGENDIAN, q->frame_count,
                   q->remaining_delay, q->remaining_samples, frame->nb_samples, frame->pts));
    return 0;
}

void ff_af_queue_remove(AudioFrameQueue *q, int samples, int64_t *pts, int64_t *duration)
{
    AudioQueueCall call = { q, pts, duration };
    size_t size = q->frames ? FFMAX(q->frame_count, 1) * sizeof(*q->frames) : 0;
    av_assert0(vive_audio_queue_remove((uintptr_t)&call, (uint8_t *)q->frames, size,
                   sizeof(*q->frames), offsetof(AudioFrame, duration), HAVE_BIGENDIAN, q->frame_count,
                   q->frame_alloc, q->remaining_delay, q->remaining_samples, samples));
}
