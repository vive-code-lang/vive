/* SPDX-License-Identifier: LGPL-2.1-or-later */
void pulse_test_out(AVFormatContext *fmt,pa_threaded_mainloop *loop,pa_stream *stream,int nonblock)
{
    PulseData *p=fmt->priv_data;
    p->mainloop=loop;p->stream=stream;p->minreq=4;p->nonblocking=nonblock;p->timestamp=10;
}
