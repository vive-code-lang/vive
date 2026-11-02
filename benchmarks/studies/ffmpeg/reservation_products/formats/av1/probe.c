#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/demux.h"

typedef struct {
    AVProbeData data;
    const FFInputFormat *format;
} Probe;

static int64_t now(clockid_t clock) {
    struct timespec t;
    clock_gettime(clock, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file) return 2;
    uint32_t count;
    if (fread(&count, sizeof(count), 1, file) != 1) return 2;
    Probe *probes = calloc(count, sizeof(*probes));
    for (uint32_t i = 0; i < count; i++) {
        uint32_t info[2];
        if (fread(info, sizeof(info), 1, file) != 1) return 2;
        unsigned char *data = calloc(1, (size_t)info[1] + AVPROBE_PADDING_SIZE);
        if (fread(data, 1, info[1], file) != info[1]) return 2;
        probes[i].data = (AVProbeData){.filename = "", .buf = data, .buf_size = (int)info[1]};
        probes[i].format = ffifmt(av_find_input_format(info[0] ? "av1" : "obu"));
    }
    if (fgetc(file) != EOF) return 2;
    fclose(file);
    int repeats = atoi(argv[2]);
    uint64_t sum = 0;
    int64_t start = now(CLOCK_MONOTONIC), cpu_start = now(CLOCK_PROCESS_CPUTIME_ID);
    for (int r = 0; r < repeats; r++) {
        for (uint32_t i = 0; i < count; i++) {
            int score = probes[i].format->read_probe(&probes[i].data);
            sum += score;
            if (repeats == 1) printf("%d\n", score);
        }
    }
    int64_t cpu = now(CLOCK_PROCESS_CPUTIME_ID) - cpu_start, wall = now(CLOCK_MONOTONIC) - start;
    if (repeats > 1) printf("%" PRId64 " %" PRId64 " %" PRIu64 "\n", wall, cpu, sum);
    for (uint32_t i = 0; i < count; i++) free(probes[i].data.buf);
    free(probes);
    return 0;
}
