/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/internal.h"

static FILE *events;
static unsigned allocation, refuse;

static void *realloc_at(void *old, size_t bytes)
{
    fprintf(events, "realloc %zu\n", bytes);
    return ++allocation == refuse ? NULL : av_realloc(old, bytes);
}

#define DEBUG 1
#define av_realloc realloc_at
#define ff_h264_dynamic_handler stock_handler
#define ff_h264_parse_sprop_parameter_sets stock_sets
#define ff_h264_parse_framesize stock_dimensions
#define ff_h264_handle_frag_packet stock_fragment
#define ff_h264_handle_aggregated_packet stock_aggregate
#define sdp_parse_fmtp_config_h264 stock_attribute
#define parse_h264_sdp_line stock_line
#define h264_close_context stock_close
#include "libavformat/rtpdec_h264.c"
#undef ff_h264_dynamic_handler
#undef ff_h264_parse_sprop_parameter_sets
#undef ff_h264_parse_framesize
#undef ff_h264_handle_frag_packet
#undef ff_h264_handle_aggregated_packet
#undef sdp_parse_fmtp_config_h264
#undef parse_h264_sdp_line
#undef h264_close_context

#define ff_h264_parse_sprop_parameter_sets checked_sets
#define ff_h264_parse_framesize checked_dimensions
int ff_h264_parse_sprop_parameter_sets(AVFormatContext *, uint8_t **, int *, const char *);
void ff_h264_parse_framesize(AVCodecParameters *, const char *);
#include <rtp_avc_sdp.h>
#undef av_realloc

static void log_event(void *ctx, int level, const char *fmt, va_list args)
{
    if (!events)
        return;
    fprintf(events, "log %d ", level);
    if (!strcmp(fmt, "Extradata set to %p (size: %d)\n")) {
        void *data = va_arg(args, void *);
        fprintf(events, "Extradata set to %s (size: %d)\n", data ? "allocated" : "null", va_arg(args, int));
    } else
        vfprintf(events, fmt, args);
}

typedef struct Subject {
    AVFormatContext *format;
    AVStream *stream;
    PayloadContext codec;
    char *trace;
    size_t length;
    int result;
} Subject;

static void observe(Subject *state, int checked, int op, char *value)
{
    events = open_memstream(&state->trace, &state->length);
    allocation = 0;
    AVCodecParameters *par = state->stream->codecpar;
    PayloadContext *codec = &state->codec;
    int result = 0;
    switch (op) {
    case 'A': {
        const char *next = value + strlen(value) + 1;
        result = (checked ? sdp_parse_fmtp_config_h264 : stock_attribute)(state->format, state->stream,
                                                                        codec, value, next);
        break;
    }
    case 'S':
        result = (checked ? ff_h264_parse_sprop_parameter_sets : stock_sets)(state->format,
                         &par->extradata, &par->extradata_size, value);
        break;
    case 'D':
        (checked ? ff_h264_parse_framesize : stock_dimensions)(par, value);
        break;
    case 'L':
    case 'N':
        result = (checked ? parse_h264_sdp_line : stock_handler.parse_sdp_a_line)(state->format,
                                                op == 'N' ? -1 : 0, codec, op == 'N' ? NULL : value);
        break;
    case 'C':
        for (int i = 0; i < 32; ++i)
            codec->packet_types_received[i] = (int8_t)value[i];
        (checked ? h264_close_context : stock_handler.close)(codec);
        break;
    }
    fclose(events);
    events = NULL;
    state->result = result;
}

static int same(const Subject *a, const Subject *b)
{
    const AVCodecParameters *p = a->stream->codecpar, *q = b->stream->codecpar;
    return a->result == b->result && !memcmp(&a->codec,&b->codec,sizeof(a->codec)) &&
           p->width == q->width && p->height == q->height && p->extradata_size == q->extradata_size &&
           !!p->extradata == !!q->extradata && (!p->extradata ||
           !memcmp(p->extradata, q->extradata, p->extradata_size + AV_INPUT_BUFFER_PADDING_SIZE)) &&
           a->length == b->length && !memcmp(a->trace,b->trace,a->length);
}

int main(void)
{
    Subject a = { 0 }, b = { 0 };
    a.format = avformat_alloc_context();
    b.format = avformat_alloc_context();
    if (!a.format || !b.format || !(a.stream = avformat_new_stream(a.format,NULL)) ||
        !(b.stream = avformat_new_stream(b.format,NULL)))
        return 1;
    av_log_set_level(AV_LOG_TRACE);
    av_log_set_callback(log_event);
    uint8_t header[6];
    unsigned n = 0, errors = 0;
    while (fread(header,1,sizeof(header),stdin) == sizeof(header)) {
        size_t size = AV_RB32(header+2);
        char *data = av_mallocz(size + 64);
        if (!data || fread(data,1,size,stdin) != size)
            return 1;
        refuse = header[1];
        observe(&a,0,header[0],data);
        observe(&b,1,header[0],data);
        if (!same(&a,&b)) {
            fprintf(stderr, "control %u (%c, %zu bytes): stock rc %d dims %dx%d mode %d profile %x/%x/%x, "
                            "candidate rc %d dims %dx%d mode %d profile %x/%x/%x\nstock: %schecked: %s",
                    n, header[0],size,a.result,a.stream->codecpar->width,a.stream->codecpar->height,
                    a.codec.packetization_mode,a.codec.profile_idc,a.codec.profile_iop,a.codec.level_idc,
                    b.result,b.stream->codecpar->width,b.stream->codecpar->height,
                    b.codec.packetization_mode,b.codec.profile_idc,b.codec.profile_iop,b.codec.level_idc,
                    a.trace,b.trace);
            return 2;
        }
        errors += a.result == AVERROR(ENOMEM);
        free(a.trace); free(b.trace); av_free(data);
        n++;
    }
    avformat_free_context(a.format);
    avformat_free_context(b.format);
    printf("%u SDP calls matched, including %u allocation failures\n",n,errors);
    return ferror(stdin);
}
