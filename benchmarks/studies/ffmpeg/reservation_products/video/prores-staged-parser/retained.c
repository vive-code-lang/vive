/* Compare normal AVParser metadata and the lifetime of caller-owned input buffers. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include <libavcodec/avcodec.h>
#include <libavutil/buffer.h>
#include <libavutil/intreadwrite.h>

struct Recorded {
    uint8_t *base;
    size_t page;
    unsigned drops;
};

static void released(void *opaque, uint8_t *data)
{
    struct Recorded *record = opaque;
    record->drops++;
    munmap(record->base, 2 * record->page);
}

static AVBufferRef *input(struct Recorded *record, unsigned size, unsigned width, int kind)
{
    record->page = (size_t)sysconf(_SC_PAGESIZE);
    record->base = mmap(NULL, record->page * 2, PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (record->base == MAP_FAILED || mprotect(record->base + record->page, record->page, PROT_NONE)) return NULL;
    uint8_t *p = record->base + record->page - size - AV_INPUT_BUFFER_PADDING_SIZE;
    if (size >= 28) {
        AV_WB32(p, kind == 1 ? size + 1 : size);
        AV_WB32(p + 4, 0x69637066);
        AV_WB16(p + 8, 20);
        AV_WB16(p + 16, width);
        AV_WB16(p + 18, 17);
        p[20] = kind == 2 ? 0x4c : 0xc0;
        p[25] = kind == 2 ? 15 : 1;
    }
    if (mprotect(record->base, record->page, PROT_READ)) return NULL;
    return av_buffer_create(p, size + AV_INPUT_BUFFER_PADDING_SIZE, released, record, AV_BUFFER_FLAG_READONLY);
}

int main(void)
{
    enum { N = 33 };
    struct Recorded record[N] = {{0}};
    AVBufferRef *retained[N] = {0};
    uint8_t *published[N] = {0};
    uint32_t widths[N] = {0};
    AVCodecParserContext *parser = av_parser_init(AV_CODEC_ID_PRORES);
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_PRORES);
    AVCodecContext *av = avcodec_alloc_context3(codec);
    if (!parser || !av) return 2;
    av->codec_tag = MKTAG('a','p','4','h');
    unsigned kept = 0, accepted = 0;
    for (unsigned i = 0; i < N; ++i) {
        /* An initial good packet, every short prefix, then bad, partial and recovered good headers. */
        unsigned length = i == 0 || i >= 29 ? 28 : i - 1;
        int kind = i == 29 ? 1 : i == 30 ? 2 : 0;
        widths[i] = 3 + i * 16;
        AVBufferRef *owner = input(&record[i], length, widths[i], kind);
        if (!owner) return 3;
        retained[i] = av_buffer_ref(owner);
        if (!retained[i] || av_buffer_get_ref_count(owner) != 2 || av_buffer_is_writable(owner)) return 4;
        uint8_t *out; int bytes;
        int used = av_parser_parse2(parser, av, &out, &bytes, owner->data, length, i, i, i * 40);
        if (used != (int)length || bytes != (int)length || (length && out != owner->data)) return 5;
        if (length) published[i] = out;
        av_buffer_unref(&owner);
        if (record[i].drops || av_buffer_get_ref_count(retained[i]) != 1) return 6;
        if (length >= 28 && kind != 1) accepted++;
        printf("call %u len %u kind %d alias %d width %d cw %d height %d ch %d fmt %d field %d structure %d\n",
               i,length,kind,!!length,parser->width,parser->coded_width,parser->height,parser->coded_height,
               parser->format,parser->field_order,parser->picture_structure);
    }
    av_parser_close(parser); avcodec_free_context(&av);
    for (unsigned i = 0; i < N; ++i) {
        if (record[i].drops || av_buffer_get_ref_count(retained[i]) != 1) return 7;
        if (published[i]) {
            if (published[i] != retained[i]->data || (i == 0 || i >= 29 ? AV_RB16(published[i] + 16) != widths[i] : published[i][0] != 0)) return 8;
            kept++;
        }
        av_buffer_unref(&retained[i]);
        if (record[i].drops != 1) return 9;
    }
    printf("done %u accepted %u retained %u drops %u\n", N,accepted,kept,N);
    return 0;
}
