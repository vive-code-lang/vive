/* SPDX-License-Identifier: LGPL-2.1-or-later */
void pulse_test_in(AVFormatContext *fmt,pa_threaded_mainloop *loop,pa_context *context,pa_stream *stream)
{
    PulseData *p=fmt->priv_data;
    p->mainloop=loop; p->context=context; p->stream=stream;
    p->fragment_size=8;p->pa_frame_size=4;p->wallclock=1;
    p->timefilter=ff_timefilter_new(1.0,2,0.001);
}
void pulse_test_in_done(AVFormatContext *fmt) {PulseData *p=fmt->priv_data;ff_timefilter_destroy(p->timefilter);}
