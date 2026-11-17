"""Relink a configured FFplay with an observer at its actual queue handoff."""
from play.upstream.observer import observed_player


OBSERVER = r'''
static VideoState *trace_player;
static SDL_Thread *observe_thread(SDL_ThreadFunction fn, const char *name, void *arg)
{
    if (!strcmp(name, "read_thread")) trace_player = arg;
    return SDL_CreateThread(fn, name, arg);
}
#undef SDL_CreateThread
#define SDL_CreateThread(fn, name, arg) observe_thread(fn, name, arg)
static int observe_wait(SDL_cond *condition, SDL_mutex *mutex, Uint32 timeout)
{
    const char *path = getenv("VIVE_FFPLAY_PRESSURE");
    if (path && trace_player && condition == trace_player->continue_read_thread &&
        trace_player->audioq.size + trace_player->videoq.size + trace_player->subtitleq.size > MAX_QUEUE_SIZE) {
        FILE *out = fopen(path, "w");
        if (!out) abort();
        fclose(out);
    }
    return SDL_CondWaitTimeout(condition, mutex, timeout);
}
#define SDL_CondWaitTimeout(condition, mutex, timeout) observe_wait(condition, mutex, timeout)

static unsigned read_calls;
static int observe_read(AVFormatContext *ic, AVPacket *packet)
{
    if (getenv("VIVE_FFPLAY_IO_FAILURE") && ++read_calls == 5) {
        ic->pb->error = AVERROR(EIO);
        return AVERROR(EIO);
    }
    return av_read_frame(ic, packet);
}
#define av_read_frame(ic, pkt) observe_read(ic, pkt)

static int observe_ref(AVPacket *out, const AVPacket *in)
{
    if (getenv("VIVE_FFPLAY_COVER_FAILURE") && trace_player && trace_player->video_st &&
        in == &trace_player->video_st->attached_pic)
        return AVERROR(ENOMEM);
    return av_packet_ref(out, in);
}
#define av_packet_ref(dst, src) observe_ref(dst, src)

static void observe_packet(PacketQueue *queue, const MyAVPacketList *item)
{
    const char *path = getenv("VIVE_FFPLAY_PACKETS");
    if (!path || !trace_player) return;
    const AVPacket *packet = item->pkt;
    char kind = queue == &trace_player->videoq ? 'v' : queue == &trace_player->audioq ? 'a' : 's';
    FILE *out = fopen(path, "a");
    if (!out) abort();
    fprintf(out, "%c %d %"PRId64" %"PRId64" %"PRId64" %d %d %u %d\n", kind, packet->stream_index,
            packet->pts, packet->dts, packet->duration, packet->size, packet->flags,
            av_adler32_update(0, packet->data, packet->size), item->serial);
    fclose(out);
}

static int observe_fifo_write(AVFifo *fifo, const void *data, size_t count)
{
    int result = av_fifo_write(fifo, data, count);
    if (result >= 0 && trace_player) {
        PacketQueue *queues[] = { &trace_player->videoq, &trace_player->audioq, &trace_player->subtitleq };
        for (unsigned k = 0; k < FF_ARRAY_ELEMS(queues); k++) {
            if (fifo != queues[k]->pkt_list) continue;
            const MyAVPacketList *items = data;
            for (size_t i = 0; i < count; i++) observe_packet(queues[k], items + i);
            break;
        }
    }
    return result;
}
#define av_fifo_write(fifo, data, count) observe_fifo_write(fifo, data, count)
'''


def traced_player(exe, work):
    def rewrite(text):
        anchor = "static const char *input_filename;"
        assert text.count(anchor) == 1
        text = text.replace(anchor, anchor + "\n" + OBSERVER)
        return '#include "libavutil/adler32.h"\n' + text
    return observed_player(exe, work, rewrite)
