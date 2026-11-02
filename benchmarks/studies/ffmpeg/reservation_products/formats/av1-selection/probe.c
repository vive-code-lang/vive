#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavformat/av1.h"
#include "libavcodec/defs.h"

static int parse(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f || fseek(f, 0, SEEK_END)) return 2;
    long size = ftell(f);
    if (size < 0 || fseek(f, 0, SEEK_SET)) return 3;
    unsigned char *bytes = calloc(size + AV_INPUT_BUFFER_PADDING_SIZE, 1);
    if (!bytes || fread(bytes, 1, size, f) != (size_t)size) return 4;
    fclose(f);
    AV1SequenceParameters seq;
    memset(&seq, 0x5a, sizeof(seq));
    int rc = ff_av1_parse_seq_header(&seq, bytes, size);
    printf("%d %u %u %u %u %u %u %u %u %u %u %u %u %u\n", rc, seq.profile, seq.level,
           seq.tier, seq.bitdepth, seq.monochrome, seq.chroma_subsampling_x, seq.chroma_subsampling_y,
           seq.chroma_sample_position, seq.color_description_present_flag, seq.color_primaries,
           seq.transfer_characteristics, seq.matrix_coefficients, seq.color_range);
    free(bytes);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) return 1;
    for (int i = 1; i < argc; i++) {
        int rc = parse(argv[i]);
        if (rc) return rc;
    }
    return 0;
}
