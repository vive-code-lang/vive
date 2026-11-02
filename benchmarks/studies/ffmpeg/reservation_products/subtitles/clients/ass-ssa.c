/* Four registered subtitle decode/encode lifetimes, including held output after close. */
#include <assert.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/callgrind.h>
#include "libavcodec/avcodec.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"

typedef struct {
    AVCodecParameters *params;
    AVRational timebase;
    AVPacket **packets;
    int count;
} Movie;
typedef struct { size_t size; uint8_t bytes[1048576]; } Tape;

static void bytes(Tape *out, const void *data, size_t size)
{
    assert(size <= sizeof(out->bytes) - out->size);
    if (size) memcpy(out->bytes + out->size, data, size);
    out->size += size;
}
static void number(Tape *out, uint64_t value)
{
    uint8_t encoded[8];
    for (unsigned i = 0; i < sizeof(encoded); i++) encoded[i] = value >> (8 * i);
    bytes(out, encoded, sizeof(encoded));
}
static void subtitle(Tape *out, const AVSubtitle *sub)
{
    number(out, sub->pts);
    number(out, sub->format);
    number(out, sub->start_display_time);
    number(out, sub->end_display_time);
    number(out, sub->num_rects);
    for (unsigned i = 0; i < sub->num_rects; i++) {
        const AVSubtitleRect *rect = sub->rects[i];
        size_t n = strlen(rect->ass);
        number(out, rect->type);
        number(out, n);
        bytes(out, rect->ass, n);
    }
}
static Movie read_movie(const char *filename, int index)
{
    AVFormatContext *context = NULL;
    Movie movie = {0};
    AVPacket *next = av_packet_alloc();
    assert(next && avformat_open_input(&context, filename, NULL, NULL) == 0);
    assert(avformat_find_stream_info(context, NULL) >= 0);
    assert(index >= 0 && (unsigned)index < context->nb_streams);
    AVStream *stream = context->streams[index];
    assert(stream->codecpar->codec_id == AV_CODEC_ID_ASS);
    movie.timebase = stream->time_base;
    movie.params = avcodec_parameters_alloc();
    assert(movie.params && avcodec_parameters_copy(movie.params, stream->codecpar) == 0);
    int status;
    while ((status = av_read_frame(context, next)) >= 0) {
        if (next->stream_index == index) {
            AVPacket *saved = av_packet_clone(next);
            assert(saved);
            av_dynarray_add(&movie.packets, &movie.count, saved);
            assert(movie.packets);
        }
        av_packet_unref(next);
    }
    assert(status == AVERROR_EOF);
    av_packet_free(&next);
    avformat_close_input(&context);
    return movie;
}
static void lifetime(const Movie *movie, Tape *tape, const char *alias)
{
    const AVCodec *decoder = avcodec_find_decoder_by_name(alias);
    const AVCodec *encoder = avcodec_find_encoder_by_name(alias);
    AVCodecContext *dec = avcodec_alloc_context3(decoder);
    AVCodecContext *enc = avcodec_alloc_context3(encoder);
    assert(dec && enc && avcodec_parameters_to_context(dec, movie->params) == 0);
    dec->pkt_timebase = movie->timebase;
    assert(avcodec_open2(dec, decoder, NULL) == 0);
    enc->time_base = (AVRational){1, 1000};
    enc->subtitle_header_size = dec->subtitle_header_size;
    enc->subtitle_header = av_mallocz(enc->subtitle_header_size + AV_INPUT_BUFFER_PADDING_SIZE);
    assert(enc->subtitle_header);
    memcpy(enc->subtitle_header, dec->subtitle_header, enc->subtitle_header_size);
    assert(avcodec_open2(enc, encoder, NULL) == 0);
    number(tape, enc->extradata_size);
    bytes(tape, enc->extradata, enc->extradata_size);
    AVSubtitle held = {0};
    uint8_t *kept = NULL;
    int kept_len = 0;
    for (int i = 0; i < movie->count; i++) {
        AVSubtitle sub = {0};
        int got = 0;
        int decoded = avcodec_decode_subtitle2(dec, &sub, &got, movie->packets[i]);
        assert(decoded >= 0);
        number(tape, decoded);
        number(tape, got);
        if (!got) continue;
        uint8_t *out = av_malloc(65536);
        assert(out);
        sub.start_display_time = 0;
        int size = avcodec_encode_subtitle(enc, out, 65536, &sub);
        assert(size >= 0);
        number(tape, size);
        bytes(tape, out, size);
        if (!kept) {
            kept = out;
            kept_len = size;
            held = sub;
        } else {
            av_free(out);
            avsubtitle_free(&sub);
        }
    }
    assert(kept);
    number(tape, dec->frame_num);
    number(tape, enc->frame_num);
    avcodec_flush_buffers(dec);
    avcodec_free_context(&enc);
    avcodec_free_context(&dec);
    bytes(tape, kept, kept_len);
    subtitle(tape, &held);
    av_free(kept);
    avsubtitle_free(&held);
}
int main(int argc, char **argv)
{
    assert(argc == 5);
    Movie movie = read_movie(argv[1], atoi(argv[2]));
    assert(movie.count == atoi(argv[3]));
    Tape *out = av_mallocz(sizeof(*out));
    assert(out);
    errno = EILSEQ;
    feclearexcept(FE_ALL_EXCEPT);
    CALLGRIND_START_INSTRUMENTATION;
    CALLGRIND_ZERO_STATS;
    for (int i = 0; i < 4; i++) lifetime(&movie, out, argv[4]);
    CALLGRIND_STOP_INSTRUMENTATION;
    int err = errno, exceptions = fetestexcept(FE_ALL_EXCEPT);
    printf("rounds=4 packets=%d bytes=%zu errno=%d exceptions=%d\n", movie.count, out->size, err, exceptions);
    assert(fwrite(out->bytes, 1, out->size, stdout) == out->size);
    for (int i = 0; i < movie.count; i++) av_packet_free(&movie.packets[i]);
    av_free(movie.packets);
    avcodec_parameters_free(&movie.params);
    av_free(out);
    return 0;
}
