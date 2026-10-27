/* Exercise the actual DRI and JPEG-LS SOS readers at a page boundary. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/mjpegdec.h"
#include "libavutil/mem.h"

extern int test_mjpeg_dri(MJpegDecodeContext *s);

int main(int argc, char **argv)
{
    if (argc != 4)
        return 2;
    FILE *f = fopen(argv[3], "rb");
    assert(f && !fseek(f, 0, SEEK_END));
    size_t n = ftell(f), page = sysconf(_SC_PAGESIZE);
    size_t pad = !strcmp(argv[2], "padded") ? AV_INPUT_BUFFER_PADDING_SIZE : 0;
    size_t area = (n+pad+page-1)/page*page;
    uint8_t *map = mmap(NULL, area+page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED && !mprotect(map+area, page, PROT_NONE));
    uint8_t *data = map+area-pad-n;
    rewind(f);
    assert(fread(data, 1, n, f) == n);
    fclose(f);
    MJpegDecodeContext *s = av_mallocz(sizeof(*s));
    s->avctx = avcodec_alloc_context3(NULL);
    s->avctx->codec_id = AV_CODEC_ID_JPEGLS;
    s->ls = 1;
    s->restart_interval = 49157;
    bytestream2_init(&s->gB, data, n);
    if (!strcmp(argv[1], "restart")) {
        int rc = test_mjpeg_dri(s);
        printf("%d %td %d\n", rc, s->gB.buffer-data, s->restart_interval);
    } else {
        int rc = ff_mjpeg_unescape_sos(s);
        assert(rc == 0);
        int bits = get_bits_left(&s->gb);
        printf("%d %td %d\n", rc, s->gB.buffer-data, bits);
        fwrite(s->gb.buffer, 1, (bits+7)/8, stdout);
    }
    av_free(s->buffer);
    avcodec_free_context(&s->avctx);
    av_free(s);
    munmap(map, area+page);
}
