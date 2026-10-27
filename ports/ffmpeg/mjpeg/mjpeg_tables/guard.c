/* Invoke the registered decoder reader with its last byte at a page boundary. */
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavcodec/mjpegdec.h"
#include "libavutil/mem.h"

int main(int argc, char **argv)
{
    if (argc != 3)
        return 2;
    size_t page = sysconf(_SC_PAGESIZE);
    unsigned size = atoi(argv[2]);
    uint8_t *pages = mmap(NULL, page * 2, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (pages == MAP_FAILED || size > 3 || mprotect(pages + page, page, PROT_NONE))
        return 2;
    uint8_t *src = pages + page - size;
    if (size)
        src[0] = size == 1 ? 0x27 : 0;
    if (size >= 2)
        src[1] = size;
    MJpegDecodeContext *s = av_mallocz(sizeof(*s));
    s->avctx = avcodec_alloc_context3(NULL);
    bytestream2_init(&s->gB, src, size);
    int rc = argv[1][0] == 'q' ? ff_mjpeg_decode_dqt(s) : ff_mjpeg_decode_dht(s);
    printf("%d %td\n", rc, s->gB.buffer - src);
    avcodec_free_context(&s->avctx);
    av_free(s);
    munmap(pages, page * 2);
    return 0;
}
