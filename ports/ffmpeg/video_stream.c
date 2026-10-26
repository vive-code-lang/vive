#include "media.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>

bool vive_y4m_header(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);
bool vive_y4m_frame(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_size(uint64_t, uint64_t, uint64_t *);
bool vive_y4m_write_header(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_y4m_write_frame(uint8_t *, size_t, uint64_t *);

// Include the newline. Zero is a clean EOF between lines, -1 is a partial line.
static int stream_line(FILE *f, uint8_t *dst, int cap) {
    for (int i = 0; i < cap; ++i) {
        int c = fgetc(f);
        if (c == EOF) return i || ferror(f) ? -1 : 0;
        dst[i] = (uint8_t)c;
        if (c == '\n') return i + 1;
    }
    return -1;
}

static bool unpack(FILE *in, FILE *out, uint64_t frames) {
    uint8_t line[128], info[28];
    int n = stream_line(in, line, sizeof line);
    uint64_t start, size;
    if (n <= 0 || !vive_y4m_header(line, (size_t)n, info, sizeof info, &start) || start != (size_t)n ||
        !vive_y4m_size(info_u32(info), info_u32(info + 4), &size) || size > SIZE_MAX - 80) return false;
    uint8_t *packet = malloc((size_t)size + 80);
    if (!packet) return false;
    bool ok = true;
    while (frames && (n = stream_line(in, packet, 80)) > 0) {
        uint64_t payload;
        if (fread(packet + n, 1, (size_t)size, in) != size ||
            !vive_y4m_frame(packet, (size_t)size + n, 0, size, &payload) ||
            !write_bytes(out, packet + payload, (size_t)size)) { ok = false; break; }
        --frames;
    }
    free(packet);
    return ok && (!frames || n == 0);
}

static bool pack(FILE *in, FILE *out, uint64_t w, uint64_t h, uint64_t fn, uint64_t fd,
                 uint64_t siting, uint64_t frames) {
    uint8_t header[128], marker[6];
    uint64_t size, header_len, marker_len;
    if (!vive_y4m_size(w, h, &size) || size > SIZE_MAX ||
        !vive_y4m_write_header(header, sizeof header, w, h, fn, fd, 0, 0, siting, &header_len) ||
        !vive_y4m_write_frame(marker, sizeof marker, &marker_len) || !write_bytes(out, header, (size_t)header_len)) return false;
    uint8_t *frame = malloc((size_t)size);
    if (!frame) return false;
    bool ok = true;
    while (frames) {
        size_t n = fread(frame, 1, (size_t)size, in);
        if (!n) { ok = !ferror(in); break; }
        if (n != size || !write_bytes(out, marker, (size_t)marker_len) || !write_bytes(out, frame, n)) {
            ok = false;
            break;
        }
        --frames;
    }
    free(frame);
    return ok;
}

static bool natural(const char *s, char **end, uint64_t *n) {
    errno = 0;
    if (*s < '0' || *s > '9') return false;
    *n = strtoull(s, end, 10);
    return !errno;
}

static bool pair(const char *s, char separator, bool allow_single, uint64_t *a, uint64_t *b) {
    char *end;
    if (!natural(s, &end, a)) return false;
    if (allow_single && !*end) { *b = 1; return true; }
    return *end == separator && natural(end + 1, &end, b) && !*end;
}

static int usage(void) {
    fputs("usage: vive-ffmpeg -f yuv4mpegpipe -i INPUT -pix_fmt yuv420p -f rawvideo OUTPUT\n"
          "       vive-ffmpeg -f rawvideo -pix_fmt yuv420p -video_size WxH -framerate N/D -i INPUT -f yuv4mpegpipe OUTPUT\n", stderr);
    return 2;
}

int video_stream_command(int argc, char **argv) {
    const char *source = NULL, *dest = NULL, *from = NULL, *to = NULL;
    bool overwrite = false;
    uint64_t w = 0, h = 0, fn = 25, fd = 1, siting = 0, frames = UINT64_MAX;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y")) { overwrite = true; continue; }
        if (!strcmp(s, "-f") && i + 1 < argc) { if (source) to = argv[++i]; else from = argv[++i]; }
        else if (!strcmp(s, "-i") && !source && i + 1 < argc) source = argv[++i];
        else if ((!strcmp(s, "-pix_fmt") || !strcmp(s, "-pixel_format")) && i + 1 < argc && !strcmp(argv[i+1], "yuv420p")) ++i;
        else if ((!strcmp(s, "-video_size") || !strcmp(s, "-s")) && !source && i + 1 < argc) {
            if (!pair(argv[++i], 'x', false, &w, &h)) return usage();
        } else if ((!strcmp(s, "-framerate") || !strcmp(s, "-r")) && !source && i + 1 < argc) {
            if (!pair(argv[++i], '/', true, &fn, &fd)) return usage();
        } else if (!strcmp(s, "-chroma_sample_location") && i + 1 < argc) {
            const char *location = argv[++i];
            if (!strcmp(location, "center")) siting = 0;
            else if (!strcmp(location, "left")) siting = 1;
            else return usage();
        } else if (!strcmp(s, "-frames:v") && source && i + 1 < argc) {
            char *end;
            if (!natural(argv[++i], &end, &frames) || *end) return usage();
        }
        else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (source && !dest && (s[0] != '-' || !strcmp(s, "-"))) dest = s;
        else return usage();
    }
    if (!source || !dest || !from || !to) return usage();
    bool decode = !strcmp(from, "yuv4mpegpipe") && !strcmp(to, "rawvideo");
    if (!decode && (strcmp(from, "rawvideo") || strcmp(to, "yuv4mpegpipe") || !w || !h)) return usage();
    FILE *in = !strcmp(source, "-") ? stdin : fopen(source, "rb");
    if (!in) { perror(source); return 1; }
    FILE *out = open_output(in, dest, overwrite);
    if (!out) { perror(dest); if (in != stdin) fclose(in); return 1; }
    bool ok = decode ? unpack(in, out, frames) : pack(in, out, w, h, fn, fd, siting, frames);
    if (in != stdin) fclose(in);
    if (fclose(out)) ok = false;
    if (!ok) fputs("invalid YUV4MPEG2 stream or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
