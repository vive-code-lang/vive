/* Public AVIO client for short reads, AVIO sizing, read errors and rewinds. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "libavformat/avformat.h"
#include "libavutil/error.h"
#include "libavutil/mem.h"

typedef struct {
    int pos, end, exhausted, reads, sizes, seeks;
    int64_t reported;
} Input;

static int read_input(void *opaque, uint8_t *bytes, int size)
{
    Input *in = opaque;
    in->reads++;
    if (in->pos == in->end)
        return in->exhausted;
    size = FFMIN(size, FFMIN(17, in->end - in->pos));
    for (int i = 0; i < size; i++)
        bytes[i] = in->pos++;
    return size;
}

static int64_t seek_input(void *opaque, int64_t offset, int whence)
{
    Input *in = opaque;
    if (whence == AVSEEK_SIZE) {
        in->sizes++;
        return in->reported;
    }
    in->seeks++;
    if (whence != SEEK_SET || offset < 0 || offset > in->end)
        return AVERROR(ESPIPE);
    return in->pos = offset;
}

static void exercise(const char *name, int frame_size, int64_t reported, int exhausted, int loop)
{
    Input in = { .end = 93, .reported = reported, .exhausted = exhausted };
    AVFormatContext *ctx = avformat_alloc_context();
    AVIOContext *io = avio_alloc_context(av_malloc(32), 32, 0, &in, read_input, NULL, seek_input);
    AVPacket *pkt = av_packet_alloc();
    AVDictionary *opts = NULL;
    ctx->pb = io;
    ctx->flags |= AVFMT_FLAG_CUSTOM_IO | AVFMT_FLAG_NOPARSE | AVFMT_FLAG_NOFILLIN;
    av_dict_set_int(&opts, "frame_size", frame_size, 0);
    av_dict_set_int(&opts, "loop", loop, 0);
    int ret = avformat_open_input(&ctx, "sample.bin", av_find_input_format("png_pipe"), &opts);
    printf("%s open %d\n", name, ret);
    if (ret >= 0) {
        for (int i = 0; i < 7; i++) {
            ret = av_read_frame(ctx, pkt);
            printf("read %d %d", i, ret);
            if (ret < 0) { puts(""); break; }
            printf(" %"PRId64" %d ", pkt->pos, pkt->size);
            for (int j = 0; j < pkt->size; j++)
                printf("%02x",pkt->data[j]);
            puts("");
            av_packet_unref(pkt);
        }
    }
    printf("avio %d %d %d %d\n", in.pos, in.reads, in.sizes, in.seeks);
    avformat_close_input(&ctx);
    av_packet_free(&pkt);
    av_dict_free(&opts);
    av_freep(&io->buffer);
    avio_context_free(&io);
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    exercise("whole", 0, 93, AVERROR_EOF, 0);
    exercise("large", 0, INT64_C(2147483648), AVERROR_EOF, 0);
    exercise("unsupported", 0, AVERROR(ENOSYS), AVERROR_EOF, 0);
    exercise("fixed-error", 25, 93, AVERROR(EIO), 0);
    exercise("fixed-rewind", 25, 93, AVERROR_EOF, 1);
    return 0;
}
