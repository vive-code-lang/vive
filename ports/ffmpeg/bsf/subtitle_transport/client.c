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
#include "libavutil/opt.h"

typedef struct Owner {
    int id, release, props_release;
    AVBuffer *body;
    struct Owner *next;
} Owner;

static Owner *owners;
static AVBSFContext *bsf;
static AVPacket *held;

static void release(void *opaque, uint8_t *data)
{
    int *count = opaque;
    assert(!*count);
    ++*count;
    av_free(data);
}

static void log_line(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log %d ", level);
        vprintf(fmt, args);
    }
}

static void open_filter(const char *name, char *options)
{
    assert(!bsf);
    if (strchr(name, ',')) {
        assert(!av_bsf_list_parse_str(name, &bsf));
        bsf->par_in->codec_id = AV_CODEC_ID_EIA_608;
    } else {
        const AVBitStreamFilter *filter = av_bsf_get_by_name(name);
        assert(filter && !av_bsf_alloc(filter, &bsf));
        bsf->par_in->codec_id = filter->codec_ids[0];
    }
    bsf->par_in->codec_type = bsf->par_in->codec_id == AV_CODEC_ID_SMPTE_436M_ANC ?
                              AVMEDIA_TYPE_DATA : AVMEDIA_TYPE_SUBTITLE;
    bsf->time_base_in = (AVRational){1, 90000};
    if (options)
        assert(av_set_options_string(bsf->priv_data, options, "=", ":") >= 0);
    int ret = av_bsf_init(bsf);
    printf("init %d %d %d %d/%d\n", ret, bsf->par_out->codec_type,
           bsf->par_out->codec_id, bsf->time_base_out.num, bsf->time_base_out.den);
}

static void send_packet(int id, const char *hex, int side_size)
{
    int size = hex ? strlen(hex) / 2 : 0;
    AVPacket *p = av_packet_alloc();
    Owner *o = av_mallocz(sizeof(*o));
    uint8_t *base = av_mallocz(size + 3 + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(p && o && base);
    o->id = id;
    o->next = owners;
    owners = o;
    p->buf = av_buffer_create(base, size + 3 + AV_INPUT_BUFFER_PADDING_SIZE,
                              release, &o->release, 0);
    p->opaque_ref = av_buffer_create(av_malloc(1), 1, release, &o->props_release, 0);
    assert(p->buf && p->opaque_ref);
    o->body = p->buf->buffer;
    p->data = base + 3;
    p->size = size;
    for (int i = 0; i < size; i++) {
        unsigned value;
        assert(sscanf(hex + 2*i, "%2x", &value) == 1);
        p->data[i] = value;
    }
    p->opaque = o;
    p->opaque_ref->data[0] = id;
    p->pts = id * 59;
    p->dts = -((int64_t)id * 3);
    p->duration = id + 2;
    p->pos = 511 + id;
    p->stream_index = id & 3;
    p->flags = AV_PKT_FLAG_KEY | (id & 1 ? AV_PKT_FLAG_DISCARD : 0);
    p->time_base = (AVRational){1, 25};
    uint8_t *side = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, side_size);
    assert(side);
    memset(side, id, side_size);
    side[0] = 9; side[1] = id; side[2] = size;
    int ret = av_bsf_send_packet(bsf, p);
    printf("send %d %d %d\n", id, ret, !!p->buf);
    av_packet_free(&p);
}

static void describe(const AVPacket *p)
{
    const Owner *props = p->opaque;
    int body = 0;
    for (const Owner *o = owners; o; o = o->next)
        if (!o->release && p->buf && p->buf->buffer == o->body)
            body = o->id;
    printf("packet %d %d %d %td %d %d %"PRId64" %"PRId64" %"PRId64" %"PRId64" %d %d/%d %d",
           p->size, props ? props->id : 0, body, p->buf ? p->data - p->buf->data : 0,
           p->opaque_ref ? p->opaque_ref->data[0] : 0,
           p->opaque_ref ? av_buffer_get_ref_count(p->opaque_ref) : 0,
           p->pts, p->dts, p->duration, p->pos, p->flags, p->time_base.num,
           p->time_base.den, p->stream_index);
    for (int n = 0; n < p->side_data_elems; n++) {
        const AVPacketSideData *s = p->side_data + n;
        printf(" side=%d:", s->type);
        for (size_t i = 0; i < s->size; i++) printf("%02x", s->data[i]);
    }
    printf(" data=");
    for (int n = 0; n < p->size; n++) printf("%02x", p->data[n]);
    putchar('\n');
}

int main(void)
{
    char *line = NULL;
    size_t capacity = 0;
    av_log_set_callback(log_line);
    while (getline(&line, &capacity, stdin) >= 0) {
        char *command = strtok(line, " \n");
        char *arg = strtok(NULL, " \n");
        switch (*command) {
        case 'O': open_filter(arg, strtok(NULL, " \n")); break;
        case 'S': {
            const char *data = strtok(NULL, " \n");
            const char *side = strtok(NULL, " \n");
            send_packet(atoi(arg), data, side ? atoi(side) : 3);
            break;
        }
        case 'R':
        case 'H': {
            AVPacket *p = av_packet_alloc();
            assert(p);
            if (arg) av_max_alloc(strtoul(arg, NULL, 10));
            int ret = av_bsf_receive_packet(bsf, p);
            av_max_alloc(SIZE_MAX);
            printf("receive %d\n", ret);
            if (!ret) {
                describe(p);
                if (*command == 'H') {
                    assert(!held);
                    held = p;
                    p = NULL;
                }
            } else {
                assert(!p->buf && !p->side_data_elems && !p->data);
            }
            av_packet_free(&p);
            break;
        }
        case 'D': printf("drain %d\n", av_bsf_send_packet(bsf, NULL)); break;
        case 'F': av_bsf_flush(bsf); break;
        case 'C': av_bsf_free(&bsf); break;
        case 'U': assert(held); describe(held); av_packet_free(&held); break;
        case 'L':
            for (Owner *o = owners; o; o = o->next)
                if (o->id == atoi(arg))
                    printf("life %d %d %d\n", o->id, o->release, o->props_release);
            break;
        }
    }
    av_packet_free(&held);
    av_bsf_free(&bsf);
    while (owners) {
        Owner *next = owners->next;
        printf("final %d %d %d\n", owners->id, owners->release, owners->props_release);
        av_free(owners);
        owners = next;
    }
    free(line);
    return ferror(stdin);
}
