/* Drive the stock WAVE muxer past 4 GiB without materializing its audio. */
/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <libavutil/channel_layout.h>
#include <libavutil/mem.h>

struct Sink { uint8_t header[80]; int64_t pos, size; };
static int write_sparse(void *opaque, const uint8_t *p, int n) {
    struct Sink *s = opaque;
    if (s->pos < sizeof(s->header)) {
        size_t count = sizeof(s->header) - (size_t)s->pos;
        if (count > (size_t)n) count = (size_t)n;
        memcpy(s->header + s->pos, p, count);
    }
    s->pos += n;
    if (s->pos > s->size) s->size = s->pos;
    return n;
}
static int64_t seek_sparse(void *opaque, int64_t offset, int whence) {
    struct Sink *s = opaque;
    if (whence == AVSEEK_SIZE) return s->size;
    if (whence == SEEK_CUR) offset += s->pos;
    else if (whence == SEEK_END) offset += s->size;
    else if (whence != SEEK_SET) return AVERROR(EINVAL);
    if (offset < 0) return AVERROR(EINVAL);
    return s->pos = offset;
}
int main(int argc, char **argv) {
    assert(argc == 3);
    const int chunk = 1048576;
    uint64_t bytes = strtoull(argv[2], NULL, 10);
    struct Sink sink = {0};
    AVFormatContext *oc = NULL;
    assert(avformat_alloc_output_context2(&oc, NULL, "wav", NULL) == 0);
    AVIOContext *io = avio_alloc_context(av_malloc(32768), 32768, 1, &sink, NULL, write_sparse, seek_sparse);
    assert(io);
    io->direct = 1;
    oc->pb = io;
    oc->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_BITEXACT;
    AVStream *s = avformat_new_stream(oc, NULL);
    assert(s);
    AVCodecParameters *cp = s->codecpar;
    cp->codec_type = AVMEDIA_TYPE_AUDIO;
    cp->codec_id = AV_CODEC_ID_PCM_U8;
    cp->format = AV_SAMPLE_FMT_U8;
    cp->sample_rate = 8000;
    cp->block_align = 1;
    cp->bits_per_coded_sample = 8;
    av_channel_layout_default(&cp->ch_layout, 1);
    s->time_base = (AVRational){1,8000};
    AVDictionary *opts = NULL;
    assert(av_dict_set(&opts, "rf64", argv[1], 0) == 0);
    assert(avformat_write_header(oc, &opts) == 0 && !opts);
    AVPacket *pkt = av_packet_alloc();
    assert(pkt && av_new_packet(pkt, chunk) == 0);
    memset(pkt->data, 0, chunk);
    for (uint64_t pos=0; pos<bytes;) {
        int n = bytes-pos < (uint64_t)chunk ? (int)(bytes-pos) : chunk;
        pkt->size = n;
        pkt->pts = pkt->dts = (int64_t)pos;
        pkt->duration = n;
        pkt->stream_index = s->index;
        assert(av_write_frame(oc, pkt) == 0);
        pos += n;
    }
    assert(av_write_trailer(oc) == 0);
    avio_flush(io);
    assert(!io->error);
    fprintf(stderr, "%lld\n", (long long)sink.size);
    assert(fwrite(sink.header, 1, sizeof(sink.header), stdout) == sizeof(sink.header));
    av_packet_free(&pkt);
    av_freep(&io->buffer);
    avio_context_free(&io);
    avformat_free_context(oc);
    return 0;
}
