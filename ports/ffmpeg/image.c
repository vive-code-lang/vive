#define _POSIX_C_SOURCE 200809L
#include "media.h"

#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

bool vive_qoi_header(const uint8_t *, size_t, uint64_t *);
Transform vive_qoi_decode;
bool vive_qoi_encode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static bool qoi_format(const char *s) { return !strcmp(s, "image2") || !strcmp(s, "image2pipe"); }

static bool dimensions(const char *s, uint64_t *w, uint64_t *h) {
    char *end;
    *w = strtoull(s, &end, 10);
    if (*end != 'x') return false;
    *h = strtoull(end + 1, &end, 10);
    return !*end && *w && *w <= UINT32_MAX && *h && *h <= UINT32_MAX;
}

static int usage(void) {
    fputs("usage: vive-ffmpeg -f rawvideo -pix_fmt rgba -video_size WxH -i RGBA -c:v qoi -f image2pipe QOI\n"
          "       vive-ffmpeg -f image2pipe -i QOI -pix_fmt rgba -f rawvideo RGBA\n", stderr);
    return 2;
}

int image_command(int argc, char **argv) {
    const char *source = NULL, *dest = NULL, *from = NULL, *to = NULL;
    uint64_t w = 0, h = 0, n = 0;
    bool overwrite = false;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y")) { overwrite = true; continue; }
        if (!strcmp(s, "-f") && i + 1 < argc) {
            if (source) to = argv[++i]; else from = argv[++i];
        } else if (!strcmp(s, "-i") && !source && i + 1 < argc) source = argv[++i];
        else if ((!strcmp(s, "-video_size") || !strcmp(s, "-s")) && !source && i + 1 < argc) {
            if (!dimensions(argv[++i], &w, &h)) return usage();
        } else if ((!strcmp(s, "-pixel_format") || !strcmp(s, "-pix_fmt")) && i + 1 < argc && !strcmp(argv[i+1], "rgba")) ++i;
        else if (!strcmp(s, "-c:v") && i + 1 < argc && !strcmp(argv[i+1], "qoi")) ++i;
        else if (!strcmp(s, "-frames:v") && i + 1 < argc && !strcmp(argv[i+1], "1")) ++i;
        else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (source && !dest && (s[0] != '-' || !strcmp(s, "-"))) dest = s;
        else return usage();
    }
    if (!source || !dest || !from || !to) return usage();
    bool encode = !strcmp(from, "rawvideo") && qoi_format(to);
    if (!encode && !(qoi_format(from) && !strcmp(to, "rawvideo"))) return usage();
    if (encode && (!w || !h)) return usage();
    struct Input in = { .file = !strcmp(source, "-") ? stdin : fopen(source, "rb") };
    if (!in.file) { perror(source); return 1; }
    bool ok = map_input(&in);
    if (ok && !encode) {
        uint64_t shape;
        ok = vive_qoi_header(in.base, in.size, &shape);
        if (ok) { w = shape >> 32; h = (uint32_t)shape; }
    }
    uint8_t *data = NULL;
    if (ok) {
        uint64_t pixels = w * h;
        if (encode) ok = pixels <= (SIZE_MAX-22) / 5 && pixels <= SIZE_MAX / 4 && in.size == pixels * 4;
        else ok = pixels && pixels <= SIZE_MAX / 4 && (pixels - 1) / 62 < in.size;
        if (ok) {
            size_t cap = encode ? (size_t)(22 + pixels * 5) : (size_t)(pixels * 4);
            data = malloc(cap);
            if (!data) ok = false;
            else if (encode) ok = vive_qoi_encode(in.base, in.size, data, cap, w, h, &n);
            else ok = vive_qoi_decode(in.base, in.size, data, cap, &n) && n == cap;
        }
    }
    if (ok) {
        FILE *file = open_output(in.file, dest, overwrite);
        if (!file) { perror(dest); ok = false; }
        else { ok = write_bytes(file, data, (size_t)n); if (fclose(file)) ok = false; }
    }
    free(data);
    if (in.base) munmap((void *)in.base, in.size);
    if (in.file != stdin) fclose(in.file);
    if (!ok) fputs("invalid or unsupported image, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
