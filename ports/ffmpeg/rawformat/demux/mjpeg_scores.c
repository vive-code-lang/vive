/* Read complete AVProbeData objects and report the competing registered scores. */
#include <stdint.h>
#include <stdio.h>
#include "libavformat/demux.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"

int main(void)
{
    static const char *const names[] = { "mjpeg", "jpeg_pipe", "mpjpeg" };
    static const char *const filenames[] = { "input.bin", "input.mjpg", "input.jpg" };
    static const char *const mimes[] = { NULL, "image/jpeg", "multipart/x-mixed-replace" };
    uint8_t head[6];
    while (fread(head, 1, sizeof(head), stdin) == sizeof(head)) {
        AVProbeData p = { .buf_size = AV_RL32(head), .filename = filenames[head[4]], .mime_type = mimes[head[5]] };
        p.buf = av_mallocz((size_t)p.buf_size + AVPROBE_PADDING_SIZE);
        if (!p.buf || fread(p.buf, 1, p.buf_size, stdin) != (size_t)p.buf_size)
            return 2;
        for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); i++) {
            const AVInputFormat *fmt = av_find_input_format(names[i]);
            if (!fmt || !ffifmt(fmt)->read_probe)
                return 2;
            printf("%d ", ffifmt(fmt)->read_probe(&p));
        }
        int score;
        const AVInputFormat *winner = av_probe_input_format3(&p, 1, &score);
        printf("%s %d\n", winner ? winner->name : "-", score);
        av_free(p.buf);
    }
    return ferror(stdin) != 0;
}
