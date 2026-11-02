/* Drive the GIF/TIFF LZW routines compiled into the original FFmpeg registration. */
#include "../bench.h"
#include <dlfcn.h>

typedef struct {
    uint32_t mode, minimum, width, height, bytes;
    uint8_t *compressed, *pixels;
} Sample;

int main(int argc, char **argv) {
    if (argc != 5 && argc != 6)
        return 2;
    int encode = !strcmp(argv[3], "encode"), reps = atoi(argv[4]);
    int capture = argc == 6 && !strcmp(argv[5], "--capture");
    void *library = dlopen(argv[1], RTLD_NOW);
    FILE *input = fopen(argv[2], "rb");
    if (!library || !input)
        return 2;
    void (*decoder_open)(void **) = dlsym(library, "ff_lzw_decode_open");
    void (*decoder_close)(void **) = dlsym(library, "ff_lzw_decode_close");
    int (*decoder_init)(void *, int, const uint8_t *, int, int) = dlsym(library, "ff_lzw_decode_init");
    int (*decoder_row)(void *, uint8_t *, int) = dlsym(library, "ff_lzw_decode");
    void (*encoder_init)(void *, uint8_t *, int, int, int, int) = dlsym(library, "ff_lzw_encode_init");
    int (*encoder_row)(void *, const uint8_t *, int) = dlsym(library, "ff_lzw_encode");
    int (*encoder_flush)(void *) = dlsym(library, "ff_lzw_encode_flush");
    int state_size = *(int *)dlsym(library, "ff_lzw_encode_state_size");
    void *encoder = malloc(state_size), *decoder = NULL;
    decoder_open(&decoder);

    unsigned count = read_u32(input), largest = 0;
    Sample *samples = calloc(count, sizeof(*samples));
    uint64_t pixels = 0;
    for (unsigned i = 0; i < count; ++i) {
        Sample *s = &samples[i];
        s->mode = read_u32(input);
        s->minimum = read_u32(input);
        s->width = read_u32(input);
        s->height = read_u32(input);
        s->bytes = read_u32(input);
        unsigned size = s->width * s->height;
        if (size > largest)
            largest = size;
        pixels += size;
        s->compressed = malloc(s->bytes + 64);
        s->pixels = malloc(size + 64);
        if (fread(s->compressed, 1, s->bytes, input) != s->bytes || fread(s->pixels, 1, size, input) != size)
            return 2;
    }
    fclose(input);

    uint8_t *output = malloc(2 * largest + 128);
    uint64_t start = 0, observation = 0;
    for (int lap = -1; lap < reps; ++lap) {
        if (lap == 0) {
            start = nanos();
            observation = 0;
        }
        for (unsigned i = 0; i < count; ++i) {
            Sample *s = &samples[i];
            unsigned size = s->width * s->height, used = size;
            if (encode) {
                encoder_init(encoder, output, 2 * size + 128, 12, s->mode, !s->mode);
                used = 0;
                for (unsigned y = 0; y < s->height; ++y) {
                    int bytes = encoder_row(encoder, s->pixels + (size_t)y * s->width, s->width);
                    if (bytes < 0)
                        return 1;
                    used += bytes;
                }
                int final = encoder_flush(encoder);
                if (final < 0)
                    return 1;
                used += final;
                observation += used + output[used / 2];
            } else {
                if (decoder_init(decoder, s->minimum, s->compressed, s->bytes, s->mode))
                    return 1;
                for (unsigned y = 0; y < s->height; ++y)
                    if (decoder_row(decoder, output + (size_t)y * s->width, s->width) != (int)s->width)
                        return 1;
                if (lap < 0 && memcmp(output, s->pixels, size))
                    return 1;
                observation += output[(lap < 0 ? 0 : (unsigned)lap) % size] + size;
            }
            if (capture && lap == 0) {
                emit_length(used);
                fwrite(output, 1, used, stdout);
            }
        }
    }
    uint64_t elapsed = nanos() - start;
    if (!capture)
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", pixels * reps, observation, elapsed);
    decoder_close(&decoder);
    for (unsigned i = 0; i < count; ++i) {
        free(samples[i].compressed);
        free(samples[i].pixels);
    }
    free(samples);
    free(encoder);
    free(output);
    dlclose(library);
    return 0;
}
