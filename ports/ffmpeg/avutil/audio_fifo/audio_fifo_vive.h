/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_audio_fifo.h>
#include "libavutil/avassert.h"

struct AVAudioFifo {
    uint8_t *planes;
    int nb_buffers, nb_samples, allocated_samples;
    int channels;
    enum AVSampleFormat sample_fmt;
    int sample_size;
};

enum { AUDIO_WRITE, AUDIO_READ, AUDIO_PEEK, AUDIO_DRAIN, AUDIO_RESET };

static size_t audio_plane_bytes(const AVAudioFifo *af)
{
    return af->nb_buffers * sizeof(uint64_t);
}

bool ff_vive_audio_plane_alloc(uint64_t capacity, uint64_t *handle)
{
    AVFifo *fifo = av_fifo_alloc2(capacity, 1, 0);
    if (!fifo) return false;
    *handle = (uintptr_t)fifo;
    return true;
}

bool ff_vive_audio_plane_free(uint64_t handle)
{
    AVFifo *fifo = (void *)(uintptr_t)handle;
    av_fifo_freep2(&fifo);
    return true;
}

bool ff_vive_audio_plane_capacity(uint64_t handle, uint64_t *capacity)
{
    AVFifo *fifo = (void *)(uintptr_t)handle;
    *capacity = av_fifo_can_read(fifo) + av_fifo_can_write(fifo);
    return true;
}

bool ff_vive_audio_plane_grow(uint64_t handle, uint64_t inc, uint64_t *status)
{
    *status = (int64_t)av_fifo_grow2((void *)(uintptr_t)handle, inc);
    return true;
}

bool ff_vive_audio_plane_transfer(uint64_t handle, uint64_t data, uint64_t index, uint64_t op,
                              uint64_t bytes, uint64_t skip, uint64_t *status)
{
    AVFifo *fifo = (void *)(uintptr_t)handle;
    void *const *planes = (void *)(uintptr_t)data;
    int ret = 0;
    switch (op) {
    case AUDIO_WRITE: ret = av_fifo_write(fifo, planes[index], bytes); break;
    case AUDIO_READ:  ret = av_fifo_read(fifo, planes[index], bytes); break;
    case AUDIO_PEEK:  ret = av_fifo_peek(fifo, planes[index], bytes, skip); break;
    case AUDIO_DRAIN: av_fifo_drain2(fifo, bytes); break;
    case AUDIO_RESET: av_fifo_reset2(fifo); break;
    default: return false;
    }
    *status = ret < 0 ? (int64_t)AVERROR_BUG : 0;
    return true;
}

bool ff_vive_audio_request_grow(uint64_t af, uint64_t samples, uint64_t *status)
{
    *status = (int64_t)av_audio_fifo_realloc((void *)(uintptr_t)af, samples);
    return true;
}

void av_audio_fifo_free(AVAudioFifo *af)
{
    if (af) {
        if (af->planes) {
            uint64_t released;
            av_assert0(vive_audio_planes_free(af->planes, audio_plane_bytes(af), af->nb_buffers, &released));
            av_free(af->planes);
        }
        av_free(af);
    }
}

AVAudioFifo *av_audio_fifo_alloc(enum AVSampleFormat fmt, int channels, int samples)
{
    int line;
    uint64_t planes, width, made;
    if (av_samples_get_buffer_size(&line, channels, samples, fmt, 1) < 0 ||
        !vive_audio_layout(channels, av_sample_fmt_is_planar(fmt), line, samples, &planes, &width))
        return NULL;
    AVAudioFifo *af = av_mallocz(sizeof(*af));
    if (!af) return NULL;
    af->channels = channels;
    af->sample_fmt = fmt;
    af->sample_size = width;
    af->nb_buffers = planes;
    af->planes = av_calloc(planes, sizeof(uint64_t));
    if (!af->planes || !vive_audio_planes_new(af->planes, audio_plane_bytes(af), planes, line, &made)) {
        av_audio_fifo_free(af);
        return NULL;
    }
    af->allocated_samples = samples;
    return af;
}

int av_audio_fifo_realloc(AVAudioFifo *af, int samples)
{
    int line, ret = av_samples_get_buffer_size(&line, af->channels, samples, af->sample_fmt, 1);
    uint64_t status;
    if (ret < 0) return ret;
    av_assert0(vive_audio_planes_grow(af->planes, audio_plane_bytes(af), af->nb_buffers, line, &status));
    if ((int64_t)status < 0) return (int)status;
    af->allocated_samples = samples;
    return 0;
}

int av_audio_fifo_write(AVAudioFifo *af, void *const *data, int samples)
{
    uint64_t after, result;
    if (!vive_audio_write(af->planes, audio_plane_bytes(af), af->nb_buffers,
                         (uintptr_t)af, (uintptr_t)data, af->nb_samples, af->allocated_samples,
                         af->sample_size, (int64_t)samples, &after, &result))
        return AVERROR(EINVAL);
    af->nb_samples = after;
    return (int)result;
}

static int audio_read(const AVAudioFifo *af, void *const *data, int samples, int offset, int op, uint64_t *after)
{
    uint64_t result;
    if (!vive_audio_read(af->planes, audio_plane_bytes(af), af->nb_buffers, (uintptr_t)data, af->nb_samples,
                        af->sample_size, (int64_t)samples, (int64_t)offset, op, after, &result))
        return AVERROR(EINVAL);
    return (int)result;
}

int av_audio_fifo_peek_at(const AVAudioFifo *af, void *const *data, int samples, int offset)
{
    uint64_t after;
    return audio_read(af, data, samples, offset, AUDIO_PEEK, &after);
}

int av_audio_fifo_peek(const AVAudioFifo *af, void *const *data, int samples)
{
    return av_audio_fifo_peek_at(af, data, samples, 0);
}

int av_audio_fifo_read(AVAudioFifo *af, void *const *data, int samples)
{
    uint64_t after;
    int ret = audio_read(af, data, samples, 0, AUDIO_READ, &after);
    if (ret >= 0) af->nb_samples = after;
    return ret;
}

int av_audio_fifo_drain(AVAudioFifo *af, int samples)
{
    uint64_t after;
    int ret = audio_read(af, NULL, samples, 0, AUDIO_DRAIN, &after);
    if (ret >= 0) af->nb_samples = after;
    return ret;
}

void av_audio_fifo_reset(AVAudioFifo *af)
{
    uint64_t after;
    av_assert0(vive_audio_reset(af->planes, audio_plane_bytes(af), af->nb_buffers, &after));
    af->nb_samples = after;
}

int av_audio_fifo_size(AVAudioFifo *af)  { return af->nb_samples; }
int av_audio_fifo_space(AVAudioFifo *af) { return af->allocated_samples - af->nb_samples; }
