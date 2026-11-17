/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg fftools/ffplay.c, copyright 2003 Fabrice Bellard. */

typedef struct FFplayAudioDevice {
    void *opaque;
    AVChannelLayout *layout;
    struct AudioParams *target;
    SDL_AudioSpec wanted, got;
} FFplayAudioDevice;

#define DEVICE ((FFplayAudioDevice *)(uintptr_t)handle)

bool ffplay_audio_environment(uint64_t handle, uint64_t *present, uint64_t *channels)
{
    const char *text = SDL_getenv("SDL_AUDIO_CHANNELS");
    *present = text != NULL;
    *channels = text ? atoi(text) : 0;
    return true;
}

bool ffplay_audio_layout_info(uint64_t handle, uint64_t *count, uint64_t *native)
{
    *count = DEVICE->layout->nb_channels;
    *native = DEVICE->layout->order == AV_CHANNEL_ORDER_NATIVE;
    return true;
}

bool ffplay_audio_default_layout(uint64_t handle, uint64_t count, uint64_t uninit)
{
    if (uninit)
        av_channel_layout_uninit(DEVICE->layout);
    av_channel_layout_default(DEVICE->layout, (int)count);
    return true;
}

bool ffplay_audio_invalid_device(void)
{
    av_log(NULL, AV_LOG_ERROR, "Invalid sample rate or channel count!\n");
    return true;
}

bool ffplay_audio_try_open(uint64_t handle, uint64_t channels, uint64_t rate,
                           uint64_t samples, uint64_t *opened)
{
    DEVICE->wanted = (SDL_AudioSpec){
        .freq = rate, .format = AUDIO_S16SYS, .channels = channels, .samples = samples,
        .callback = sdl_audio_callback, .userdata = DEVICE->opaque
    };
    audio_dev = SDL_OpenAudioDevice(NULL, 0, &DEVICE->wanted, &DEVICE->got,
                                    SDL_AUDIO_ALLOW_FREQUENCY_CHANGE | SDL_AUDIO_ALLOW_CHANNELS_CHANGE);
    *opened = audio_dev != 0;
    return true;
}

bool ffplay_audio_log_retry(uint64_t handle)
{
    av_log(NULL, AV_LOG_WARNING, "SDL_OpenAudio (%d channels, %d Hz): %s\n",
           DEVICE->wanted.channels, DEVICE->wanted.freq, SDL_GetError());
    return true;
}

bool ffplay_audio_exhausted(void)
{
    av_log(NULL, AV_LOG_ERROR, "No more combinations to try, audio open failed\n");
    return true;
}

bool ffplay_audio_negotiated(uint64_t handle, uint64_t *format, uint64_t *rate,
                             uint64_t *channels, uint64_t *size)
{
    *format = DEVICE->got.format;
    *rate = DEVICE->got.freq;
    *channels = DEVICE->got.channels;
    *size = DEVICE->got.size;
    return true;
}

bool ffplay_audio_format_error(uint64_t handle)
{
    av_log(NULL, AV_LOG_ERROR, "SDL advised audio format %d is not supported!\n", DEVICE->got.format);
    return true;
}

bool ffplay_audio_channel_error(uint64_t handle)
{
    av_log(NULL, AV_LOG_ERROR, "SDL advised channel count %d is not supported!\n", DEVICE->got.channels);
    return true;
}

bool ffplay_audio_assign_target(uint64_t handle, uint64_t rate)
{
    DEVICE->target->fmt = AV_SAMPLE_FMT_S16;
    DEVICE->target->freq = (int)rate;
    return true;
}

bool ffplay_audio_copy_layout(uint64_t handle, uint64_t *status)
{
    *status = av_channel_layout_copy(&DEVICE->target->ch_layout, DEVICE->layout);
    return true;
}

bool ffplay_audio_buffer_sizes(uint64_t handle, uint64_t *frame, uint64_t *bps)
{
    struct AudioParams *p = DEVICE->target;
    p->frame_size = av_samples_get_buffer_size(NULL, p->ch_layout.nb_channels, 1, p->fmt, 1);
    p->bytes_per_sec = av_samples_get_buffer_size(NULL, p->ch_layout.nb_channels, p->freq, p->fmt, 1);
    *frame = p->frame_size;
    *bps = p->bytes_per_sec;
    return true;
}

bool ffplay_audio_size_error(void)
{
    av_log(NULL, AV_LOG_ERROR, "av_samples_get_buffer_size failed\n");
    return true;
}
#undef DEVICE
