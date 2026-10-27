/* Feed page-terminated views to the actual marker and software scan readers. */
#include <assert.h>
#include <limits.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/mjpegdec.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

static void number(int32_t value)
{
    uint8_t b[4];
    AV_WL32(b, value);
    fwrite(b, 1, 4, stdout);
}

int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    FILE *input = fopen(argv[1], "rb");
    MJpegDecodeContext *s = av_mallocz(sizeof(*s));
    s->avctx = avcodec_alloc_context3(NULL);
    size_t page = sysconf(_SC_PAGESIZE);
    uint8_t h[5];
    while (fread(h, 1, sizeof(h), input) == sizeof(h)) {
        unsigned n = AV_RL32(h + 1), mode = h[0];
        size_t pad = mode == 1 || mode == 2 ? AV_INPUT_BUFFER_PADDING_SIZE : 0;
        size_t area = (n + pad + page - 1) / page * page;
        uint8_t *map = mmap(NULL, area+page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
        assert(map != MAP_FAILED && !mprotect(map+area, page, PROT_NONE));
        uint8_t *data = map+area-pad-n;
        assert(fread(data, 1, n, input) == n);
        const uint8_t *at = data;
        int tag = ff_mjpeg_find_marker(&at, data+n);
        number(tag);
        number(at-data);

        if (s->buffer)
            memset(s->buffer, 0x5a, s->buffer_size);
        s->avctx->codec_id = mode == 2 ? AV_CODEC_ID_MJPEGB : AV_CODEC_ID_MJPEG;
        s->ls = mode == 1;
        bytestream2_init(&s->gB, data, n);
        if (mode == 3) {
            av_freep(&s->buffer);
            s->buffer_size = 0;
            av_max_alloc(1);
        }
        int rc = ff_mjpeg_unescape_sos(s);
        if (mode == 3) {
            av_max_alloc(INT_MAX);
            assert(rc == AVERROR(ENOMEM));
        }
        number(rc);
        number(s->gB.buffer-data);
        if (!rc) {
            int bits = get_bits_left(&s->gb);
            number(bits);
            number(s->gb.buffer == data);
            size_t len = (bits+7)/8;
            fwrite(s->gb.buffer, 1, len, stdout);
            if (mode != 2) {
                for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; i++)
                    assert(s->gb.buffer[len+i] == 0);
            }
        }
        munmap(map, area+page);
    }
    av_free(s->buffer);
    avcodec_free_context(&s->avctx);
    av_free(s);
    fclose(input);
    return ferror(stdout) != 0;
}
