/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <assert.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/mem.h"

typedef struct Input {
    struct Input *next;
    AVBuffer *body;
    unsigned id, freed, properties_freed;
} Input;

static Input *inputs;
static AVPacket *held;
static AVBSFContext *ctx;

static void released(void *opaque, uint8_t *data)
{
    unsigned *count = opaque;
    assert(*count == 0);
    ++*count;
    av_free(data);
}

static void log_line(void *unused, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_ERROR) {
        printf("log ");
        vprintf(fmt, args);
    }
}

static void open_filter(void)
{
    const AVBitStreamFilter *filter = av_bsf_get_by_name("truehd_core");
    assert(filter && !av_bsf_alloc(filter, &ctx));
    ctx->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
    ctx->par_in->codec_id = AV_CODEC_ID_TRUEHD;
    ctx->par_in->sample_rate = 48000;
    ctx->time_base_in = (AVRational){1, 48000};
    assert(!av_bsf_init(ctx));
    assert(ctx->par_out->codec_id == AV_CODEC_ID_TRUEHD && ctx->par_out->sample_rate == 48000);
}

static void describe(const AVPacket *p)
{
    Input *input = p->opaque;
    assert(input && p->buf && p->opaque_ref && p->side_data_elems == 1);
    assert(p->side_data[0].type == AV_PKT_DATA_STRINGS_METADATA && p->side_data[0].size == 3);
    printf("packet %u %d %d %td %d %d %u %"PRId64" %"PRId64" %"PRId64" %"PRId64
           " %d %d/%d %d %02x%02x%02x ", input->id, p->size,
           !input->freed && p->buf->buffer == input->body, p->data - p->buf->data,
           av_buffer_get_ref_count(p->buf), av_buffer_get_ref_count(p->opaque_ref),
           p->opaque_ref->data[0], p->pts, p->dts, p->duration, p->pos, p->flags,
           p->time_base.num, p->time_base.den, p->stream_index,
           p->side_data[0].data[0], p->side_data[0].data[1], p->side_data[0].data[2]);
    for (int i = 0; i < p->size; i++) printf("%02x", p->data[i]);
    putchar('\n');
}

static void receive(size_t limit, int keep)
{
    AVPacket *p = av_packet_alloc();
    assert(p);
    av_max_alloc(limit);
    int rc = av_bsf_receive_packet(ctx, p);
    av_max_alloc(SIZE_MAX);
    printf("receive %d\n", rc);
    if (!rc) {
        describe(p);
        if (keep) {
            assert(!held);
            held = p;
            p = NULL;
        }
    } else {
        assert(!p->buf && !p->data && !p->opaque_ref && !p->side_data_elems);
    }
    av_packet_free(&p);
}

static void exercise(unsigned id, unsigned shared, size_t limit, unsigned keep, const char *hex)
{
    const int prefix = 7;
    size_t size = strlen(hex) / 2;
    Input *input = av_mallocz(sizeof(*input));
    AVPacket *p = av_packet_alloc(), *peer = NULL;
    uint8_t *base = av_mallocz(prefix + size + AV_INPUT_BUFFER_PADDING_SIZE);
    uint8_t *original = av_malloc(size + 1);
    assert(input && p && base && original);
    input->next = inputs;
    inputs = input;
    input->id = id;
    p->buf = av_buffer_create(base, prefix + size + AV_INPUT_BUFFER_PADDING_SIZE,
                              released, &input->freed, 0);
    p->opaque_ref = av_buffer_create(av_malloc(1), 1, released, &input->properties_freed, 0);
    assert(p->buf && p->opaque_ref);
    input->body = p->buf->buffer;
    p->data = base + prefix;
    p->size = size;
    for (size_t i = 0; i < size; i++) {
        unsigned value;
        assert(sscanf(hex + 2*i, "%2x", &value) == 1);
        original[i] = p->data[i] = value;
    }
    p->opaque = input;
    p->opaque_ref->data[0] = id;
    p->pts = id * 19; p->dts = -(int64_t)id * 7;
    p->duration = id + 1; p->pos = id + 913;
    p->flags = AV_PKT_FLAG_KEY | (id & 1 ? AV_PKT_FLAG_DISCARD : 0);
    p->time_base = (AVRational){1001, 48000};
    p->stream_index = id % 4;
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 3);
    assert(side);
    side[0] = 20; side[1] = id; side[2] = size;
    if (shared) {
        peer = av_packet_clone(p);
        assert(peer);
    }
    int rc = av_bsf_send_packet(ctx, p);
    printf("send %u %d %d\n", id, rc, !!p->buf);
    assert(!rc && !p->data && !p->opaque_ref && !p->side_data_elems);
    av_packet_free(&p);
    receive(limit, keep);
    if (peer) {
        assert(peer->size == size && !memcmp(original, peer->data, size));
        printf("peer %u %d %d\n", id, av_buffer_get_ref_count(peer->buf),
               av_buffer_get_ref_count(peer->opaque_ref));
        av_packet_free(&peer);
    }
    printf("release %u %u %u\n", id, input->freed, input->properties_freed);
    av_free(original);
}

int main(void)
{
    char *line = NULL;
    size_t capacity = 0;
    av_log_set_callback(log_line);
    while (getline(&line, &capacity, stdin) >= 0) {
        switch (line[0]) {
        case 'P': {
            AVCodecParserContext *parser = av_parser_init(AV_CODEC_ID_TRUEHD);
            assert(parser);
            av_parser_close(parser);
            break;
        }
        case 'O': open_filter(); break;
        case 'S': {
            unsigned id, shared, keep;
            size_t limit;
            int offset;
            assert(sscanf(line + 1, "%u %u %zu %u %n", &id, &shared, &limit, &keep, &offset) == 4);
            char *hex = line + 1 + offset;
            hex[strcspn(hex, "\n")] = 0;
            exercise(id, shared, limit ? limit : SIZE_MAX, keep, hex);
            break;
        }
        case 'R': receive(SIZE_MAX, 0); break;
        case 'D': printf("drain %d\n", av_bsf_send_packet(ctx, NULL)); break;
        case 'F': av_bsf_flush(ctx); break;
        case 'C': av_bsf_free(&ctx); break;
        case 'U': describe(held); av_packet_free(&held); break;
        }
    }
    assert(!held && !ctx);
    while (inputs) {
        Input *next = inputs->next;
        assert(inputs->freed == 1 && inputs->properties_freed == 1);
        av_free(inputs);
        inputs = next;
    }
    free(line);
    return ferror(stdin);
}
