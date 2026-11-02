#include <stdio.h>
#include <stdlib.h>
#include "libavcodec/defs.h"
#include "libavformat/av1.h"
#include "libavformat/avio.h"
#include "libavutil/mem.h"

static void bytes(const uint8_t *data, int size)
{
    if (!size) putchar('-');
    for (int i = 0; i < size; i++) printf("%02x", data[i]);
}

int main(int argc, char **argv)
{
    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        if (!f || fseek(f, 0, SEEK_END)) return 1;
        int size = ftell(f);
        if (size < 0 || fseek(f, 0, SEEK_SET)) return 2;
        uint8_t *input = calloc(size + AV_INPUT_BUFFER_PADDING_SIZE, 1);
        if (!input || fread(input, 1, size, f) != (size_t)size) return 3;
        fclose(f);

        AVIOContext *pb = NULL;
        if (avio_open_dyn_buf(&pb) < 0) return 4;
        int stream = ff_av1_filter_obus(pb, input, size);
        uint8_t *written = NULL;
        int written_size = avio_close_dyn_buf(pb, &written);
        if (written_size < 0) return 5;
        printf("%d %d ", stream, written_size);
        bytes(written, written_size);
        av_free(written);

        uint8_t *output = NULL;
        int offset = -777;
        int result = ff_av1_filter_obus_buf(input, &output, &size, &offset);
        printf(" %d %d %d %s ", result, size, offset, output == input ? "input" : output ? "new" : "untouched");
        if (result >= 0) bytes(output + offset, size); else putchar('-');
        putchar('\n');
        if (output != input) av_free(output);
        free(input);
    }
    return 0;
}
