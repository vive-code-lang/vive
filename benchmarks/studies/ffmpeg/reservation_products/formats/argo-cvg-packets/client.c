/* Original registered Argonaut CVG read/write with a fixed resident AVIO sink. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavformat/avformat.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

typedef struct Memory {
    uint8_t *bytes;
    int size, capacity, pos, reads, writes, seeks;
} Memory;

static int input(void *opaque, uint8_t *out, int len)
{
    Memory *m = opaque;
    m->reads++;
    if (m->pos == m->size) return AVERROR_EOF;
    if (len > m->size - m->pos) len = m->size - m->pos;
    memcpy(out, m->bytes + m->pos, len);
    m->pos += len;
    return len;
}

static int output(void *opaque, const uint8_t *src, int len)
{
    Memory *m = opaque;
    m->writes++;
    if (len > m->capacity - m->pos) return AVERROR(ENOSPC);
    memcpy(m->bytes + m->pos, src, len);
    m->pos += len;
    if (m->pos > m->size) m->size = m->pos;
    return len;
}

static int64_t move(void *opaque, int64_t pos, int whence)
{
    Memory *m = opaque;
    if (whence == AVSEEK_SIZE) return m->size;
    if (whence != SEEK_SET || pos < 0 || pos > m->capacity) return AVERROR(EINVAL);
    m->seeks++;
    return m->pos = pos;
}

static AVIOContext *context(Memory *m, int writer)
{
    AVIOContext *pb = avio_alloc_context(av_malloc(4096), 4096, writer, m,
                                         writer ? NULL : input, writer ? output : NULL, move);
    pb->seekable = AVIO_SEEKABLE_NORMAL;
    return pb;
}

static void begin(void) { CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; }
static void end(void) { CALLGRIND_STOP_INSTRUMENTATION; }

static int write_file(Memory *mem, const char *shape, int length, int measure, int carry)
{
    AVFormatContext *fmt = NULL;
    if (avformat_alloc_output_context2(&fmt, NULL, "argo_cvg", "held.CVG") < 0) return 3;
    AVStream *st = avformat_new_stream(fmt, NULL);
    st->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    st->codecpar->codec_id = AV_CODEC_ID_ADPCM_PSX;
    st->codecpar->sample_rate = 22050;
    st->codecpar->block_align = 16;
    av_channel_layout_default(&st->codecpar->ch_layout, 1);
    AVIOContext *pb = context(mem, 1);
    fmt->pb = pb;
    AVPacket *p = av_packet_alloc(), *held = av_packet_alloc();
    if (av_new_packet(p, length) < 0) return 4;
    for (int i = 0; i < length; i++) p->data[i] = carry ? 255 : (i * 31 + 13) & 255;
    if (av_packet_ref(held, p) < 0 || avformat_write_header(fmt, NULL) < 0) return 5;
    avio_flush(pb);
    int64_t samples = 0;
    for (int i = 0; i < carry; i++) {
        p->pts = p->dts = samples;
        p->duration = (int64_t)length / 16 * 28;
        samples += p->duration;
        if (av_write_frame(fmt, p) < 0) return 6;
    }
    avio_flush(pb);
    int shape_sizes[] = {16, 48, 272, 528, length - 864};
    int count = !strcmp(shape, "irregular") ? 5 : 1, offset = 0, ret = 0;
    if (measure) begin();
    for (int i = 0; i < count; i++) {
        p->data = held->data + offset;
        p->size = count == 1 ? length : shape_sizes[i];
        p->pts = p->dts = samples;
        p->duration = p->size / 16 * 28;
        samples += p->duration;
        ret = av_write_frame(fmt, p);
        if (ret < 0) break;
        offset += p->size;
    }
    if (measure) end();
    if (ret < 0 || av_write_trailer(fmt) < 0) return 7;
    avio_flush(pb);
    av_packet_free(&p);
    avformat_free_context(fmt);
    int expected = (carry + 1) * length + 16;
    if (mem->size != expected || AV_RL32(mem->bytes) != expected - 8 ||
        memcmp(mem->bytes + 12 + carry * length, held->data, length)) return 8;
    uint64_t total = 0;
    for (int i = 0; i < mem->size - 4; i++) total += mem->bytes[i];
    uint32_t wire = AV_RL32(mem->bytes + mem->size - 4);
    if (wire != (uint32_t)total || (carry && total <= UINT32_MAX)) return 9;
    printf("writer %d %d %d %d %d sum %"PRIu64" checksum %08x held %d refs %d\n",
           length, count, mem->size, mem->writes, mem->seeks, total, wire, held->size, av_buffer_get_ref_count(held->buf));
    av_packet_free(&held);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    return 0;
}

static int read_file(Memory *mem, int expected)
{
    mem->pos = mem->reads = mem->seeks = 0;
    AVIOContext *pb = context(mem, 0);
    AVFormatContext *fmt = avformat_alloc_context();
    fmt->pb = pb;
    fmt->flags |= AVFMT_FLAG_CUSTOM_IO;
    if (avformat_open_input(&fmt, "held.CVG", av_find_input_format("argo_cvg"), NULL) < 0) return 10;
    AVPacket *p = av_packet_alloc(), *held = av_packet_alloc();
    int count = 0, bytes = 0, result = 0;
    begin();
    while (bytes < expected) {
        result = av_read_frame(fmt, p);
        if (result < 0) break;
        if (!count) av_packet_ref(held, p);
        count++;
        bytes += p->size;
        av_packet_unref(p);
    }
    end();
    avformat_close_input(&fmt);
    av_packet_free(&p);
    if (result < 0 || bytes != expected || held->size <= 0 || memcmp(held->data, mem->bytes + 12, held->size)) return 11;
    printf("reader %d %d %d %d held %d refs %d\n", count, bytes, mem->reads, mem->seeks, held->size, av_buffer_get_ref_count(held->buf));
    av_packet_free(&held);
    av_freep(&pb->buffer);
    avio_context_free(&pb);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    int length = atoi(argv[3]), writer = !strcmp(argv[1], "write");
    int carry = !strcmp(argv[2], "carry") ? 257 : 0;
    Memory m = {.capacity = (carry + 1) * length + 32};
    m.bytes = av_malloc(m.capacity);
    int ret = write_file(&m, argv[2], length, writer, carry);
    if (!ret && !writer) ret = read_file(&m, length);
    if (!ret && !carry) fwrite(m.bytes, 1, m.size, stdout);
    av_free(m.bytes);
    return ret;
}
