/* Observe raw G.726 input through the actual registered header/packet, AVIO,
 * AVFormatContext and independently retained AVBuffer references. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/error.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavcodec/packet.h"
#include "libavformat/avformat.h"
#include "libavformat/demux.h"

typedef struct RawIO {
    uint8_t *data;
    int size, pos, quantum, fail, error, fired;
} RawIO;

static int deny_stream;
AVStream *__real_avformat_new_stream(AVFormatContext *, const AVCodec *);
AVStream *__wrap_avformat_new_stream(AVFormatContext *s, const AVCodec *c)
{
    return deny_stream ? NULL : __real_avformat_new_stream(s, c);
}

static int refill(void *opaque, uint8_t *dst, int size)
{
    RawIO *r = opaque;
    if (r->fail >= 0 && r->pos >= r->fail && (!r->fired || r->error == AVERROR(EIO))) {
        r->fired = 1;
        return r->error;
    }
    if (r->pos >= r->size)
        return AVERROR_EOF;
    if (size > r->quantum)
        size = r->quantum;
    if (size > r->size - r->pos)
        size = r->size - r->pos;
    if (r->fail > r->pos && size > r->fail - r->pos)
        size = r->fail - r->pos;
    memcpy(dst, r->data + r->pos, size);
    r->pos += size;
    return size;
}

static int64_t seek_io(void *opaque, int64_t offset, int whence)
{
    RawIO *r = opaque;
    if (whence == AVSEEK_SIZE)
        return r->size;
    if ((whence & ~AVSEEK_FORCE) != SEEK_SET || offset < 0 || offset > r->size)
        return AVERROR(EINVAL);
    r->pos = offset;
    return offset;
}

int main(int argc, char **argv)
{
    AVFormatContext *s = avformat_alloc_context();
    AVDictionary *opts = NULL;
    AVIOContext *io;
    AVPacket *pkt = av_packet_alloc(), *held[2] = { NULL, NULL };
    const AVInputFormat *fmt = av_find_input_format(argv[2]);
    RawIO r = { 0 };
    int i, entries = 0, status, width = atoi(argv[3]), rate = atoi(argv[4]);
    FILE *f = fopen(argv[1], "rb");
    av_log_set_level(AV_LOG_QUIET);
    r.size = atoi(argv[5]);
    r.data = av_malloc(r.size ? r.size : 1);
    if (fread(r.data, 1, r.size, f) != (size_t)r.size)
        return 2;
    fclose(f);
    r.quantum = atoi(argv[6]); r.fail = atoi(argv[7]); r.error = -atoi(argv[8]);
    deny_stream = atoi(argv[9]);
    io = avio_alloc_context(av_malloc(256), 256, 0, &r, refill, NULL, atoi(argv[10]) ? seek_io : NULL);
    s->pb = io;
    av_dict_set_int(&opts, "code_size", width, 0);
    av_dict_set_int(&opts, "sample_rate", rate, 0);
    status = avformat_open_input(&s, NULL, fmt, &opts);
    av_dict_free(&opts);
    fprintf(stderr, "OPEN %d %u %d %d\n", status, s ? s->nb_streams : 0, r.pos, r.fired);
    if (status >= 0) {
        const AVCodecParameters *par = s->streams[0]->codecpar;
        fprintf(stderr, "STREAM %d %d %d %d %"PRId64"\n", par->codec_id, par->sample_rate,
                par->bits_per_coded_sample, par->ch_layout.nb_channels, par->bit_rate);
        for (i = 0; i < 4; i++) {
            status = ffifmt(fmt)->read_packet(s, pkt);
            fprintf(stderr, "READ %d %d %d %d %"PRId64" %d %d %d\n",
                    i, status, pkt->size, pkt->flags, pkt->pos, pkt->stream_index, r.pos, r.fired);
            if (status >= 0 && entries < 2) {
                held[entries] = av_packet_clone(pkt);
                if (!held[entries++])
                    return 3;
            }
            av_packet_unref(pkt);
            if (status < 0 && status != AVERROR(EAGAIN))
                break;
        }
        avformat_close_input(&s);
    }
    av_packet_free(&pkt);
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_freep(&r.data);
    for (i = 0; i < entries; i++) {
        fprintf(stderr, "HELD %d %d %"PRId64" %d\n", i, held[i]->size, held[i]->pos, held[i]->flags);
        fwrite(held[i]->data, 1, held[i]->size, stdout);
        av_packet_free(&held[i]);
    }
    return 0;
}
