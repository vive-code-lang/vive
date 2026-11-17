/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after adxdec.c. Exercise the callbacks through ff_adx_demuxer. */
#undef avio_seek
#include "libavutil/file.h"
#include "libavutil/opt.h"

typedef struct Input {
    uint8_t *data;
    int size, pos, chunk, seek, fault;
} Input;

static int read_input(void *opaque, uint8_t *dst, int len)
{
    Input *in = opaque;
    int take = FFMIN3(in->size - in->pos, in->chunk, len);
    if (in->fault >= 0)
        take = FFMIN(take, in->fault - in->pos);
    if (take > 0) {
        memcpy(dst, in->data + in->pos, take);
        in->pos += take;
    } else {
        take = in->fault >= 0 && in->pos >= in->fault ? AVERROR(EIO) : AVERROR_EOF;
    }
    printf("read %d %d %d\n", len, take, in->pos);
    return take;
}

static int64_t seek_input(void *opaque, int64_t offset, int whence)
{
    Input *in = opaque;
    int64_t target = offset;
    printf("io-seek %"PRId64" %d\n", offset, whence);
    if (whence == AVSEEK_SIZE) return in->size;
    if (in->seek == 2) return AVERROR(EIO);
    if (whence == SEEK_END) target += in->size;
    else if (whence == SEEK_CUR) target += in->pos;
    else if (whence != SEEK_SET) return AVERROR(EINVAL);
    if (target < 0 || target > in->size) return AVERROR(EINVAL);
    return in->pos = target;
}

static void message(void *s, int level, const char *format, va_list args)
{
    printf("log %d ", level);
    vprintf(format, args);
}

static void probe_cases(void)
{
    static const int offsets[] = {0, 1, 2, 4, 7, 8, 9, 10, 32, 255, 256, 65535};
    uint8_t *buf = av_mallocz(65540 + AVPROBE_PADDING_SIZE);
    AVProbeData probe = { .buf = buf };
    for (int i = 0; i < FF_ARRAY_ELEMS(offsets); i++) {
        int offset = offsets[i];
        const int sizes[] = {0, 1, 2, 3, 4, 7, 8, 11, 12, offset+2, offset+3, offset+4, offset+5, 65540};
        for (int kind = 0; kind < 8; kind++) {
            memset(buf, 0, 65540);
            AV_WB16(buf, kind == 7 ? 0x8001 : 0x8000);
            AV_WB16(buf+2, offset);
            if (offset >= 8) {
                memcpy(buf+offset-2, "(c)CRI", 6);
                if (kind < 6) buf[offset-2+kind] ^= 1;
            }
            for (int j = 0; j < FF_ARRAY_ELEMS(sizes); j++) {
                probe.buf_size = sizes[j];
                printf("probe %d %d %d %d\n", offset, kind, sizes[j], ff_adx_demuxer.read_probe(&probe));
            }
        }
    }
    av_free(buf);
}

static void print_blob(const uint8_t *bytes, int size)
{
    for (int i = 0; i < size; i++) printf("%02x", bytes[i]);
    putchar('\n');
}

int main(int argc, char **argv)
{
    AVFormatContext *s;
    ADXDemuxerContext *c;
    AVPacket *pkt;
    size_t length;
    Input in = {0};
    int rc;
    if (argc == 2 && !strcmp(argv[1], "probe")) {
        probe_cases();
        return 0;
    }
    if (argc != 9 || av_file_map(argv[1], &in.data, &length, 0, NULL) < 0) return 2;
    in.size = length;
    in.seek = atoi(argv[2]);
    in.chunk = atoi(argv[4]);
    in.fault = atoi(argv[5]);
    allocation_fault = argv[6];
    s = avformat_alloc_context();
    c = av_mallocz(sizeof(*c));
    c->rawctx.class = ff_adx_demuxer.p.priv_class;
    av_opt_set_defaults(c);
    c->rawctx.raw_packet_size = atoi(argv[7]);
    s->priv_data = c;
    s->iformat = &ff_adx_demuxer.p;
    s->pb = avio_alloc_context(av_malloc(atoi(argv[3])), atoi(argv[3]), 0, &in,
                               read_input, NULL, in.seek ? seek_input : NULL);
    if (in.seek == 2) s->pb->direct = 1;
    av_log_set_callback(message);
    rc = ff_adx_demuxer.read_header(s);
    printf("header %d %u %d %"PRId64"\n", rc, s->nb_streams, c->header_size, avio_tell(s->pb));
    if (s->nb_streams) {
        AVStream *st = s->streams[0];
        AVCodecParameters *par = st->codecpar;
        printf("stream %d %d %d %d %"PRId64" %d/%d %d %d\n", par->codec_type, par->codec_id,
               par->sample_rate, par->ch_layout.nb_channels, par->bit_rate, st->time_base.num,
               st->time_base.den, ffstream(st)->need_parsing, par->extradata_size);
        print_blob(par->extradata, par->extradata_size);
    }
    if (rc >= 0) {
        if (atoi(argv[8])) avio_seek(s->pb, 0, SEEK_SET);
        pkt = av_packet_alloc();
        do {
            rc = ff_adx_demuxer.read_packet(s, pkt);
            printf("packet %d %d %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d\n",
                   rc, pkt->size, pkt->flags, pkt->stream_index, pkt->pos, pkt->pts, pkt->dts,
                   pkt->duration, !!pkt->buf);
            print_blob(pkt->data, pkt->size);
            av_packet_unref(pkt);
        } while (rc >= 0);
        av_packet_free(&pkt);
    }
    printf("end %"PRId64" %d %d\n", avio_tell(s->pb), s->pb->eof_reached, s->pb->error);
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
    av_file_unmap(in.data, length);
    return 0;
}
