/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Exercise the public parser and AVBSF interfaces; preserve every output byte. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/avcodec.h"
#include "libavcodec/bsf.h"
#include "libavutil/display.h"
#include "libavutil/mem.h"

typedef struct {
    AVBSFContext *bsf;
    AVPacket *out, *first;
    FILE *trace;
    const char *mode;
    uint8_t *header;
    int header_size, input, output, refused, last_error, released, matrices, extras;
} Probe;

static uint8_t *read_file(const char *name, int *size)
{
    FILE *f = fopen(name, "rb");
    if (!f || fseek(f, 0, SEEK_END) || (*size = ftell(f)) < 0 || fseek(f, 0, SEEK_SET))
        exit(2);
    uint8_t *p = av_mallocz((size_t)*size + AV_INPUT_BUFFER_PADDING_SIZE);
    if (!p || fread(p, 1, *size, f) != (size_t)*size || fclose(f)) exit(2);
    return p;
}

static void number(Probe *p, int64_t value)
{
    if (fwrite(&value, sizeof(value), 1, p->trace) != 1) exit(2);
}

static void bytes(Probe *p, const uint8_t *data, size_t size)
{
    number(p, size);
    if (size && fwrite(data, 1, size, p->trace) != size) exit(2);
}

static void release(void *opaque, uint8_t *data)
{
    ++((Probe *)opaque)->released;
    av_free(data);
}

static int receive(Probe *p)
{
    AVPacket *pkt = p->out;
    int err = av_bsf_receive_packet(p->bsf, pkt);
    number(p, err);
    if (err < 0) {
        if (err != AVERROR(EAGAIN) && err != AVERROR_EOF) {
            ++p->refused;
            p->last_error = err;
        }
        return err;
    }
    ++p->output;
    number(p, pkt->pts); number(p, pkt->dts); number(p, pkt->duration);
    number(p, pkt->pos); number(p, pkt->flags); number(p, pkt->stream_index);
    number(p, !!pkt->opaque_ref);
    bytes(p, pkt->data, pkt->size);
    number(p, pkt->side_data_elems);
    for (int i = 0; i < pkt->side_data_elems; i++) {
        const AVPacketSideData *side = &pkt->side_data[i];
        number(p, side->type);
        bytes(p, side->data, side->size);
        p->matrices += side->type == AV_PKT_DATA_DISPLAYMATRIX;
        p->extras += side->type == AV_PKT_DATA_NEW_EXTRADATA;
    }
    av_packet_unref(pkt);
    return 0;
}

static void send_packet(Probe *p, AVPacket *pkt)
{
    int err = av_bsf_send_packet(p->bsf, pkt);
    number(p, err);
    if (err < 0) exit(3);
    while (receive(p) == 0) {}
}

static void submit(Probe *p, const uint8_t *data, int size, int key)
{
    int i = p->input++;
    AVPacket *pkt = av_packet_alloc();
    if (!pkt || av_new_packet(pkt, size) < 0) exit(2);
    memcpy(pkt->data, data, size);
    pkt->pts = 93 + i * 3;
    pkt->dts = 91 + i * 3;
    pkt->duration = 3;
    pkt->pos = 1001 + i;
    pkt->stream_index = 2;
    pkt->flags = key ? AV_PKT_FLAG_KEY : 0;
    uint8_t *side = av_packet_new_side_data(pkt, AV_PKT_DATA_A53_CC, 3);
    if (!side) exit(2);
    side[0] = 0xfa; side[1] = i; side[2] = 0xff;
    pkt->opaque_ref = av_buffer_create(av_malloc(1), 1, release, p, 0);
    if (!pkt->opaque_ref) exit(2);
    if (!i && p->header) {
        side = av_packet_new_side_data(pkt, AV_PKT_DATA_NEW_EXTRADATA, p->header_size);
        if (!side) exit(2);
        memcpy(side, p->header, p->header_size);
    }
    if (!strcmp(p->mode, "matrix") || !strcmp(p->mode, "bad-matrix")) {
        int32_t matrix[9];
        av_display_rotation_set(matrix, (i & 1) ? -37.0 : 90.0);
        av_display_matrix_flip(matrix, i & 1, (i >> 1) & 1);
        if (!strcmp(p->mode, "bad-matrix")) matrix[6] = 1;
        side = av_packet_new_side_data(pkt, AV_PKT_DATA_DISPLAYMATRIX, sizeof(matrix));
        if (!side) exit(2);
        memcpy(side, matrix, sizeof(matrix));
    }
    if (!strcmp(p->mode, "filler")) {
        static const uint8_t filler[] = { 0,0,1,12,255,128, 0,0,1,6,3,2,255,255,128 };
        if (av_grow_packet(pkt, sizeof(filler)) < 0) exit(2);
        memcpy(pkt->data + size, filler, sizeof(filler));
    }
    if (!p->first && !(p->first = av_packet_clone(pkt))) exit(2);
    if (!strcmp(p->mode, "alloc-refuse") && !i) av_max_alloc(1);
    send_packet(p, pkt);
    if (!strcmp(p->mode, "alloc-refuse") && !i) av_max_alloc(SIZE_MAX);
    av_packet_free(&pkt);
}

int main(int argc, char **argv)
{
    if (argc != 7) return 2;
    const enum AVCodecID codec = !strcmp(argv[1], "h264") ? AV_CODEC_ID_H264 :
                                 !strcmp(argv[1], "hevc") ? AV_CODEC_ID_HEVC : AV_CODEC_ID_VVC;
    Probe p = { .mode = argv[4], .trace = fopen(argv[6], "wb") };
    if (!p.trace) return 2;
    av_log_set_level(AV_LOG_QUIET);
    int parsed = av_bsf_list_parse_str(argv[2], &p.bsf);
    int init = parsed, early = 0, eof = 0, flushed = 0;
    number(&p, parsed);
    if (parsed < 0) goto finish;
    p.bsf->par_in->codec_type = AVMEDIA_TYPE_VIDEO;
    p.bsf->par_in->codec_id = codec;
    p.bsf->time_base_in = (AVRational) { 1, 90000 };
    if (strcmp(argv[5], "-")) {
        p.header = read_file(argv[5], &p.header_size);
        p.bsf->par_in->extradata = av_memdup(p.header, p.header_size + AV_INPUT_BUFFER_PADDING_SIZE);
        p.bsf->par_in->extradata_size = p.header_size;
    }
    init = av_bsf_init(p.bsf);
    number(&p, init);
    if (init < 0) goto finish;
    bytes(&p, p.bsf->par_out->extradata, p.bsf->par_out->extradata_size);
    p.out = av_packet_alloc();
    early = receive(&p);
    if (early != AVERROR(EAGAIN)) return 3;
    int size;
    uint8_t *data = read_file(argv[3], &size);
    if (!strcmp(p.mode, "single")) {
        submit(&p, data, size, 0);
    } else {
        AVCodecParserContext *parser = av_parser_init(codec);
        AVCodecContext *avctx = avcodec_alloc_context3(NULL);
        if (!parser || !avctx) return 3;
        avctx->codec_id = codec;
        for (int pos = 0;;) {
            uint8_t *au;
            int n;
            int used = av_parser_parse2(parser, avctx, &au, &n, data + pos, size - pos,
                                        AV_NOPTS_VALUE, AV_NOPTS_VALUE, pos);
            if (used < 0 || (!used && !n && pos < size)) return 3;
            if (n) submit(&p, au, n, parser->key_frame == 1);
            if (pos == size && !n) break;
            pos += used;
        }
        av_parser_close(parser);
        avcodec_free_context(&avctx);
    }
    av_free(data);
    send_packet(&p, NULL);
    eof = receive(&p);
    if (eof != AVERROR_EOF) return 3;
    av_bsf_flush(p.bsf);
    flushed = receive(&p);
    if (flushed != AVERROR(EAGAIN)) return 3;
    if (p.first) send_packet(&p, p.first);
    send_packet(&p, NULL);
    finish:
    av_packet_free(&p.first);
    av_packet_free(&p.out);
    av_bsf_free(&p.bsf);
    av_free(p.header);
    if (fclose(p.trace) || p.input != p.released) return 3;
    printf("{\"parse\":%d,\"init\":%d,\"early\":%d,\"eof\":%d,\"flush\":%d,"
           "\"input\":%d,\"output\":%d,\"refused\":%d,\"last_error\":%d,"
           "\"matrices\":%d,\"new_extradata\":%d,\"buffers_released\":%d}\n",
           parsed, init, early, eof, flushed, p.input, p.output, p.refused,
           p.last_error, p.matrices, p.extras, p.released);
    return 0;
}
