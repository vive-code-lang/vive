/* Observe the actual FFplay queue. Record media before the SDL thread consumes it. */
static void observe_audio_frame(const Frame *slot)
{
    const AVFrame *frame = slot->frame;
    int bytes;
    int64_t fields[9];
    FILE *out;

    if (!frame || !frame->nb_samples)
        return;
    out = fopen(getenv("VIVE_AUDIO_FRAMES"), "ab");
    bytes = av_samples_get_buffer_size(NULL, frame->ch_layout.nb_channels, frame->nb_samples, frame->format, 1);
    fields[0] = slot->serial;
    fields[1] = slot->pos;
    memcpy(&fields[2], &slot->pts, sizeof slot->pts);
    memcpy(&fields[3], &slot->duration, sizeof slot->duration);
    fields[4] = frame->ch_layout.nb_channels;
    fields[5] = frame->sample_rate;
    fields[6] = frame->format;
    fields[7] = frame->nb_samples;
    fields[8] = bytes;
    fwrite(fields, sizeof fields, 1, out);
    fwrite(frame->extended_data[0], 1, bytes, out);
    fclose(out);
}

static int observe_sink(AVFilterContext *sink, AVFrame *frame, int flags)
{
    int status = av_buffersink_get_frame_flags(sink, frame, flags);
    const char *form = getenv("VIVE_AUDIO_FRAME_FIELDS");
    if (status >= 0 && frame->nb_samples && form) {
        if (!strcmp(form, "no-pts")) frame->pts = AV_NOPTS_VALUE;
        if (!strcmp(form, "negative-pts")) frame->pts -= INT64_C(1000001);
        if (!strcmp(form, "no-position")) av_buffer_unref(&frame->opaque_ref);
    }
    return status;
}
#define av_buffersink_get_frame_flags observe_sink

static SDL_AudioDeviceID observe_open(const char *name, int capture, const SDL_AudioSpec *wanted,
                                      SDL_AudioSpec *got, int changes)
{
    static int attempts;
    const char *mutate = getenv("VIVE_AUDIO_OBTAINED");
    int reject = atoi(getenv("VIVE_AUDIO_REJECT"));
    FILE *out = fopen(getenv("VIVE_AUDIO_ATTEMPTS"), "a");
    SDL_AudioDeviceID id;
    SDL_AudioSpec offered = *wanted;

    fprintf(out, "%u %d %u\n", wanted->channels, wanted->freq, wanted->samples);
    fclose(out);
    if (++attempts <= reject) {
        SDL_SetError("injected device refusal");
        return 0;
    }
    if (mutate && !strcmp(mutate, "stereo")) offered.channels = 2;
    if (mutate && !strcmp(mutate, "frequency")) offered.freq = 11025;
    id = SDL_OpenAudioDevice(name, capture, &offered, got, changes);
    if (id && mutate) {
        if (!strcmp(mutate, "format")) got->format = AUDIO_U8;
        if (!strcmp(mutate, "channels")) got->channels = 0;
        if (!strcmp(mutate, "rate")) got->freq = 0;
    }
    return id;
}
#define SDL_OpenAudioDevice observe_open
