/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include "libavcodec/codec_par.h"
#include "libavutil/log.h"

#define INPUT_FORMAT "w64"
#define main original_input_client
#include "../../pcm/format/input_client.c"
#undef main

void *av_malloc(size_t);
void av_free(void *);
int avio_get_str16le(AVIOContext *, int, char *, int);
int av_dict_set(AVDictionary **, const char *, const char *, int);
static void *failed_text;

void *w64_test_av_malloc(size_t size)
{
    if (getenv("W64_FAIL_ALLOC") && size == 61) {
        fputs("summary allocation failed\n", stderr);
        return NULL;
    }
    return av_malloc(size);
}

void w64_test_av_free(void *ptr)
{
    if (ptr && ptr == failed_text) {
        fputs("failed summary text released\n", stderr);
        failed_text = NULL;
    }
    av_free(ptr);
}

int w64_test_avio_get_str16le(AVIOContext *pb, int maxlen, char *dst, int size)
{
    if (getenv("W64_FAIL_READ") && maxlen == 60 && size == 60) {
        fputs("summary string read failed\n", stderr);
        failed_text = dst;
        return AVERROR(EIO);
    }
    return avio_get_str16le(pb, maxlen, dst, size);
}

int w64_test_av_dict_set(AVDictionary **dict, const char *key, const char *value, int flags)
{
    if (getenv("W64_FAIL_STORE") && (flags & AV_DICT_DONT_STRDUP_VAL) && !strcmp(key, "FAIL")) {
        fputs("summary dictionary consumed text on failure\n", stderr);
        av_free((void *)value);
        return AVERROR(ENOMEM);
    }
    return av_dict_set(dict, key, value, flags);
}

typedef struct {
    Input input;
    AVFormatContext *format;
    AVIOContext *other;
    int switched;
} ReboundInput;

static int read_and_rebind(void *opaque, uint8_t *buf, int size)
{
    ReboundInput *input = opaque;
    if (!input->switched && input->input.at >= 40) {
        input->format->pb = input->other;
        input->switched = 1;
    }
    return read_input(&input->input, buf, size);
}

static int summary_rebind(const char *path)
{
    uint8_t *data = NULL;
    size_t size;
    if (av_file_map(path, &data, &size, 0, NULL) < 0) return 2;
    AVFormatContext *format = avformat_alloc_context();
    Input second = { data, size, 0, 1 };
    AVIOContext *other = avio_alloc_context(av_malloc(1), 1, 0, &second, read_input, NULL, seek_input);
    ReboundInput first = { { data, size, 0, 1 }, format, other };
    AVIOContext *io = avio_alloc_context(av_malloc(1), 1, 0, &first, read_and_rebind, NULL, NULL);
    format->pb = io;
    format->flags |= AVFMT_FLAG_CUSTOM_IO;
    int ret = avformat_open_input(&format, NULL, av_find_input_format("w64"), NULL);
    printf("open %d rebound %d\n", ret, first.switched);
    if (ret >= 0) {
        const AVDictionaryEntry *title = av_dict_get(format->metadata, "title", NULL, 0);
        if (title) printf("title %s\n", title->value);
        avformat_close_input(&format);
    }
    av_freep(&io->buffer);
    avio_context_free(&io);
    av_freep(&other->buffer);
    avio_context_free(&other);
    av_file_unmap(data, size);
    return 0;
}

/* The format callback may replace the public codec parameters before the
 * original block alignment and timestamp writes resume. */
static AVFormatContext *warning_format;
static AVCodecParameters *warning_previous;

static void rebind_on_alignment(void *context, int level, const char *message, va_list args)
{
    if (context != warning_format || warning_previous || !strstr(message, "invalid block_align"))
        return;
    AVStream *stream = warning_format->streams[0];
    AVCodecParameters *next = avcodec_parameters_alloc();
    if (!next || avcodec_parameters_copy(next, stream->codecpar) < 0)
        exit(3);
    warning_previous = stream->codecpar;
    next->sample_rate = 16001;
    stream->codecpar = next;
}

static int format_rebind(const char *path)
{
    AVFormatContext *s = avformat_alloc_context();
    warning_format = s;
    av_log_set_callback(rebind_on_alignment);
    int ret = avformat_open_input(&s, path, av_find_input_format("w64"), NULL);
    av_log_set_callback(av_log_default_callback);
    printf("open %d rebound %d\n", ret, warning_previous != NULL);
    if (ret >= 0) {
        AVStream *stream = s->streams[0];
        printf("align %d previous %d timebase %d/%d\n", stream->codecpar->block_align,
               warning_previous ? warning_previous->block_align : -1,
               stream->time_base.num, stream->time_base.den);
        avformat_close_input(&s);
    }
    avcodec_parameters_free(&warning_previous);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc == 3 && !strcmp(argv[1], "summary-rebind"))
        return summary_rebind(argv[2]);
    if (argc == 3 && !strcmp(argv[1], "format-rebind"))
        return format_rebind(argv[2]);
    return original_input_client(argc, argv);
}
