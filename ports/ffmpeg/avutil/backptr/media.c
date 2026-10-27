/* Author lossless MSZH pictures with literal pixels and repeated runs.
   libavformat writes the AVI. The raw file is the independent display oracle. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <libavformat/avformat.h>
#include <libavutil/mem.h>

enum { WIDTH = 32, HEIGHT = 16, BYTES = WIDTH * HEIGHT * 3 };

static int encode(uint8_t *packet, const uint8_t *raw, unsigned back) {
    unsigned pos = 0, cursor = 0, mask = 0, bit = 0;
    while (pos < BYTES) {
        if (!bit) {
            mask = cursor++;
            packet[mask] = 0;
            bit = 128;
        }
        if (pos < back) {
            memcpy(packet + cursor, raw + pos, 4);
            cursor += 4;
            pos += 4;
        } else {
            unsigned count = BYTES - pos < 128 ? BYTES - pos : 128;
            unsigned code = ((count / 4 - 1) << 11) | back;
            packet[mask] |= bit;
            packet[cursor++] = (uint8_t)code;
            packet[cursor++] = (uint8_t)(code >> 8);
            pos += count;
        }
        bit >>= 1;
    }
    return (int)cursor;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    AVFormatContext *avi = NULL;
    assert(avformat_alloc_output_context2(&avi, NULL, "avi", argv[1]) >= 0);
    AVStream *stream = avformat_new_stream(avi, NULL);
    stream->time_base = (AVRational){1, 12};
    AVCodecParameters *p = stream->codecpar;
    p->codec_type = AVMEDIA_TYPE_VIDEO;
    p->codec_id = AV_CODEC_ID_MSZH;
    p->codec_tag = MKTAG('M','S','Z','H');
    p->width = WIDTH;
    p->height = HEIGHT;
    p->bits_per_coded_sample = 24;
    p->format = AV_PIX_FMT_BGR24;
    p->extradata_size = 8;
    p->extradata = av_mallocz(8 + AV_INPUT_BUFFER_PADDING_SIZE);
    p->extradata[4] = 2; /* LCL RGB24 */
    p->extradata[7] = 1; /* MSZH */
    assert(avio_open(&avi->pb, argv[1], AVIO_FLAG_WRITE) >= 0);
    assert(avformat_write_header(avi, NULL) >= 0);
    FILE *expected = fopen(argv[2], "wb");
    assert(expected);
    const unsigned periods[] = {1, 2, 3, 4, 5, 8, 17, 64};
    AVPacket *packet = av_packet_alloc();
    for (unsigned frame = 0; frame < 32; ++frame) {
        unsigned back = periods[frame % 8];
        uint8_t raw[BYTES], encoded[BYTES + 64];
        for (unsigned i = 0; i < BYTES; ++i) raw[i] = (uint8_t)(13*frame + 47*(i%back));
        int size = encode(encoded, raw, back);
        assert(av_new_packet(packet, size) >= 0);
        memcpy(packet->data, encoded, size);
        packet->pts = packet->dts = frame;
        packet->duration = 1;
        packet->flags = AV_PKT_FLAG_KEY;
        assert(av_interleaved_write_frame(avi, packet) >= 0);
        for (int y = HEIGHT - 1; y >= 0; --y)
            assert(fwrite(raw + y*WIDTH*3, 1, WIDTH*3, expected) == WIDTH*3);
    }
    fclose(expected);
    assert(av_write_trailer(avi) >= 0);
    av_packet_free(&packet);
    avio_closep(&avi->pb);
    avformat_free_context(avi);
}
