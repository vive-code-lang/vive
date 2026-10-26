/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Physical packet witness. Writes every audio packet unchanged, including an
   encoder's Xing/Info frame. Libavformat's logical demuxer removes that frame. */
#include "stream.h"
#include <inttypes.h>
#include <string.h>

int main(int argc, char **argv)
{
    bool short_audio = argc == 3 && !strcmp(argv[1], "--allow-short-audio");
    if (argc != 2 && !short_audio) return 2;
    const char *path = argv[argc-1];
    FILE *in = !strcmp(path, "-") ? stdin : fopen(path, "rb");
    if (!in) return 2;
    struct MpaReader r = {.input = in, .allow_short_audio = short_audio};
    int status = 0;
    for (;;) {
        const uint8_t *packet = (const uint8_t *)&r;
        size_t size = SIZE_MAX;
        uint64_t pos = UINT64_MAX;
        if (!mpa_reader_next(&r, &packet, &size, &pos)) {
            if (packet != (const uint8_t *)&r || size != SIZE_MAX || pos != UINT64_MAX) return 3;
            status = 1;
            break;
        }
        if (!packet) break;
        if (fwrite(packet, 1, size, stdout) != size || fflush(stdout)) { status = 1; break; }
        fprintf(stderr, "%"PRIu64" %zu\n", pos, size);
    }
    if (in != stdin) fclose(in);
    return status;
}
