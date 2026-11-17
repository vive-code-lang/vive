/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Test instrumentation included after the upstream FFmpeg declarations. */
static int fault, observing, calls, closes, errors, warnings, failures[6];
static void event(int id)
{
    if (observing)
        fputc(id, stdout);
}

static int refuse(int id)
{
    if (fault != id)
        return 0;
    fault = 0;
    failures[id]++;
    av_max_alloc(1);
    return 1;
}

static int observed_new(AVPacket *pkt, int size)
{
    int bad = refuse(1);
    event('N');
    int ret = av_new_packet(pkt, size);
    if (bad) av_max_alloc(INT_MAX);
    return ret;
}

static void *observed_malloc(size_t size)
{
    int bad = refuse(2);
    event('S');
    void *p = av_malloc(size);
    if (bad) av_max_alloc(INT_MAX);
    return p;
}

static int observed_open(AVIOContext **io)
{
    int bad = refuse(3);
    event('O');
    int ret = avio_open_dyn_buf(io);
    if (bad) av_max_alloc(INT_MAX);
    return ret;
}

static int observed_finalize(AVPacket *pkt, AVIOContext **io, int index)
{
    int bad = refuse(4);
    event('F');
    int ret = ff_rtp_finalize_packet(pkt, io, index);
    if (bad) av_max_alloc(INT_MAX);
    return ret;
}

static void observed_write(AVIOContext *io, const uint8_t *buf, int size)
{
    int bad = refuse(5);
    event('W');
    avio_write(io, buf, size);
    if (bad) av_max_alloc(INT_MAX);
}

static void observed_drop(AVIOContext **io) { event('D'); ffio_free_dyn_buf(io); }
static void observed_freep(void *p)         { event('P'); av_freep(p); }
static void observed_free(void *p)          { event('C'); av_free(p); }
static void observed_unref(AVPacket *p)     { event('U'); av_packet_unref(p); }
#define av_new_packet observed_new
#define av_malloc observed_malloc
#define avio_open_dyn_buf observed_open
#define ff_rtp_finalize_packet observed_finalize
#define avio_write observed_write
#define ffio_free_dyn_buf observed_drop
#define av_freep observed_freep
#define av_free observed_free
#define av_packet_unref observed_unref
