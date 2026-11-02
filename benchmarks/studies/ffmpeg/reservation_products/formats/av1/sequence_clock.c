#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include "libavcodec/defs.h"
#include "libavformat/av1.h"
#include "libavutil/mem.h"

struct input { uint8_t *bytes; int size; };

static uint64_t now(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc < 4) return 1;
    int rounds = atoi(argv[2]);
    int filtering = !strcmp(argv[1], "packet");
    int count = argc - 3;
    struct input *inputs = calloc(count, sizeof(*inputs));
    for (int i = 0; i < count; i++) {
        FILE *f = fopen(argv[i+3], "rb");
        if (!f || fseek(f, 0, SEEK_END)) return 2;
        inputs[i].size = ftell(f);
        if (inputs[i].size < 0 || fseek(f, 0, SEEK_SET)) return 3;
        inputs[i].bytes = calloc(inputs[i].size + AV_INPUT_BUFFER_PADDING_SIZE, 1);
        if (!inputs[i].bytes || fread(inputs[i].bytes, 1, inputs[i].size, f) != (size_t)inputs[i].size) return 4;
        fclose(f);
    }
    uint64_t checksum = 0;
    uint64_t start = now();
    for (int r = 0; r < rounds; r++) {
        for (int i = 0; i < count; i++) {
            const uint8_t *input = inputs[i].bytes;
            int size = inputs[i].size;
            if (filtering) {
                uint8_t *output = NULL;
                int offset = -777;
                int status = ff_av1_filter_obus_buf(input, &output, &size, &offset);
                checksum += (uint32_t)status + (uint32_t)offset + (uint32_t)size;
                if (status == 0 && size) checksum += output[offset] + output[offset+size-1];
                if (output != input) av_free(output);
            } else {
                AV1SequenceParameters seq;
                memset(&seq, 0x5a, sizeof(seq));
                int status = ff_av1_parse_seq_header(&seq, input, size);
                checksum += (uint32_t)status + seq.profile + seq.level + seq.tier + seq.bitdepth +
                    seq.monochrome + seq.chroma_subsampling_x + seq.chroma_subsampling_y +
                    seq.chroma_sample_position + seq.color_description_present_flag + seq.color_primaries +
                    seq.transfer_characteristics + seq.matrix_coefficients + seq.color_range;
            }
        }
    }
    uint64_t elapsed = now() - start;
    printf("%llu %llu %llu\n", (unsigned long long)elapsed, (unsigned long long)rounds * count,
           (unsigned long long)checksum);
    for (int i = 0; i < count; i++) free(inputs[i].bytes);
    free(inputs);
    return 0;
}
