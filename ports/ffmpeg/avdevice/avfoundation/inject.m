/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included in a test-only build of the original Objective-C translation
 * unit so generated media enters its actual registered read_packet method. */
void avf_test_open(AVFormatContext *s)
{
    AVFContext *c=s->priv_data;
    pthread_mutex_init(&c->frame_lock,NULL);
    c->audio_stream_index=7; c->video_stream_index=3;
    c->pixel_format=AV_PIX_FMT_BGRA;
}
void avf_test_frame(AVFormatContext *s,CMSampleBufferRef frame,int audio)
{
    AVFContext *c=s->priv_data;
    if (audio) {
        AVFAudioReceiver *r=[[AVFAudioReceiver alloc] initWithContext:c];
        [r captureOutput:nil didOutputSampleBuffer:frame fromConnection:nil];
        [r release];
    } else {
        AVFFrameReceiver *r=[[AVFFrameReceiver alloc] initWithContext:c];
        [r captureOutput:nil didOutputSampleBuffer:frame fromConnection:nil];
        [r release];
    }
}
void avf_test_audio(AVFormatContext *s,int planar,int width,int channels,int initial)
{
    AVFContext *c=s->priv_data;
    c->audio_non_interleaved=planar;
    c->audio_bits_per_sample=width*8;
    c->audio_channels=channels;
    c->audio_buffer_size=initial;
    c->audio_buffer=av_malloc(initial);
}
void avf_test_quit(AVFormatContext *s) { ((AVFContext*)s->priv_data)->observed_quit=1; }
