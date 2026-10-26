#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "apng/command.h"
#include "mjpeg/codec.h"
#include "pam/codec.h"
#include "png_file.h"
#include "png_output.h"
#include "pnm/codec.h"
#include "pnm/stream.h"
#include "swscale/image_buffer.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

bool vive_qoi_header(const uint8_t *, size_t, uint64_t *);
Transform vive_qoi_decode;
bool vive_qoi_encode(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

static bool image_format(const char *s) { return !strcmp(s, "image2") || !strcmp(s, "image2pipe"); }

struct Netpbm {
    const char *codec, *narrow, *wide;
    uint64_t kind;
};

static const struct Netpbm netpbm[] = {
    {"pbm", "monow", NULL, 4},
    {"pgm", "gray", "gray16be", 5},
    {"ppm", "rgb24", "rgb48be", 6},
};

struct PamFormat {
    const char *name;
    uint64_t depth, maxval;
};

static const struct PamFormat pam_formats[] = {
    {"monob", 1, 1}, {"gray", 1, 255}, {"gray16be", 1, 65535},
    {"ya8", 2, 255}, {"ya16be", 2, 65535}, {"rgb24", 3, 255},
    {"rgb48be", 3, 65535}, {"rgba", 4, 255}, {"rgba64be", 4, 65535},
};

struct Image {
    uint64_t width, height, size;
    const char *format;
    Transform *decode;
};

static const struct Netpbm *netpbm_codec(const char *name) {
    for (size_t i = 0; name && i < sizeof netpbm / sizeof *netpbm; ++i)
        if (!strcmp(name, netpbm[i].codec)) return &netpbm[i];
    return NULL;
}

static bool mjpeg_picture(const uint8_t *src, size_t len, uint8_t *dst, size_t cap, uint64_t *written) {
    uint64_t consumed;
    return vive_mjpeg_decode(src, len, dst, cap, written, &consumed);
}

static bool image_decoder(const char *codec, const struct Input *in, struct Image *im) {
    uint64_t shape, kind, maxval, raster, depth, consumed;
    if ((!codec || !strcmp(codec, "qoi")) && vive_qoi_header(in->base, in->size, &shape)) {
        im->width = shape >> 32;
        im->height = (uint32_t)shape;
        im->decode = vive_qoi_decode;
    } else if ((!codec || !strcmp(codec, "png")) &&
               vive_png_file_header(in->base, in->size, &im->width, &im->height)) {
        im->decode = vive_png_file_decode_ffmpeg;
    } else if ((!codec || netpbm_codec(codec)) &&
               vive_pnm_info(in->base, in->size, &kind, &im->width, &im->height,
                             &maxval, &raster, &im->size)) {
        const struct Netpbm *pnm = &netpbm[(kind - 1) % 3];
        if (codec && strcmp(codec, pnm->codec)) return false;
        im->format = maxval <= 255 ? pnm->narrow : pnm->wide;
        im->decode = vive_pnm_decode;
        return true;
    } else if ((!codec || !strcmp(codec, "pam")) &&
               vive_pam_info(in->base, in->size, &im->width, &im->height, &depth,
                             &maxval, &raster, &im->size, &consumed)) {
        maxval = depth == 1 && maxval == 1 ? 1 : maxval <= 255 ? 255 : 65535;
        for (size_t i = 0; i < sizeof pam_formats / sizeof *pam_formats; ++i) {
            if (pam_formats[i].depth == depth && pam_formats[i].maxval == maxval) {
                im->format = pam_formats[i].name;
                im->decode = vive_pam_decode;
                return true;
            }
        }
        return false;
    } else if ((!codec || !strcmp(codec, "mjpeg")) &&
               vive_mjpeg_info(in->base, in->size, &im->width, &im->height, &kind, &im->size)) {
        static const char *const layouts[] = {"gray", "yuvj444p", "yuvj422p", "yuvj420p",
                                              "gray16le", "yuv444p16le", "yuv422p16le", "yuv420p16le",
                                              "bgr24", "abgr", "bgr48le", "rgba64le",
                                              "gbrp", "gbrp16le", "gbrap", "yuva444p", "yuvj440p",
                                              "yuvj411p", "yuv444p", "yuv422p", "yuv420p", "yuv440p", "yuv411p",
                                              "yuva420p", "yuva444p16le", "yuva420p16le"};
        if (kind >= sizeof layouts / sizeof *layouts) return false;
        im->format = layouts[kind];
        im->decode = mjpeg_picture;
        return true;
    } else return false;
    if (!im->width || !im->height || im->width > SIZE_MAX / 4 / im->height) return false;
    uint64_t pixels = im->width * im->height;
    if (im->decode == vive_qoi_decode && (pixels-1) / 62 >= in->size) return false;
    im->size = pixels * 4;
    im->format = "rgba";
    return true;
}

static bool dimensions(const char *s, uint64_t *w, uint64_t *h) {
    char *end;
    *w = strtoull(s, &end, 10);
    if (*end != 'x') return false;
    *h = strtoull(end + 1, &end, 10);
    return !*end && *w && *w <= UINT32_MAX && *h && *h <= UINT32_MAX;
}

static int usage(void) {
    fputs("usage: vive-ffmpeg -f rawvideo -pix_fmt FORMAT -video_size WxH -i RAW -c:v png|qoi|pbm|pgm|ppm|pam -f image2pipe IMAGE\n"
          "       vive-ffmpeg -f image2pipe [-c:v png|qoi|pbm|pgm|ppm|pam|mjpeg] -i IMAGE [-s WxH] [-sws_flags neighbor|bilinear|bicubic] -pix_fmt FORMAT -f rawvideo RAW\n", stderr);
    return 2;
}

int image_command(int argc, char **argv) {
    if (apng_command_requested(argc, argv)) return apng_command(argc, argv);
    const char *source = NULL, *dest = NULL, *from = NULL, *to = NULL, *decoder = NULL, *encoder = NULL;
    const char *raw = NULL;
    struct Image im = {0};
    struct ViveImageTarget target = { .filter=VIVE_SWS_BICUBIC };
    uint64_t n = 0, frames = UINT64_MAX;
    bool overwrite = false, adam7 = false, explicit_pred = false, exit_on_error = false;
    unsigned pred = 4;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y")) { overwrite = true; continue; }
        if (!strcmp(s, "-xerror")) { exit_on_error = true; continue; }
        if (!strcmp(s, "-f") && i + 1 < argc) {
            if (source) to = argv[++i]; else from = argv[++i];
        } else if (!strcmp(s, "-i") && !source && i + 1 < argc) source = argv[++i];
        else if ((!strcmp(s, "-video_size") || !strcmp(s, "-s")) && !source && i + 1 < argc) {
            if (!dimensions(argv[++i], &im.width, &im.height)) return usage();
        } else if (!strcmp(s, "-s") && source && i + 1 < argc) {
            if (!dimensions(argv[++i], &target.width, &target.height)) return usage();
        } else if (!strcmp(s, "-sws_flags") && i + 1 < argc) {
            const char *mode = argv[++i];
            if (!strcmp(mode, "neighbor")) target.filter = VIVE_SWS_POINT;
            else if (!strcmp(mode, "bilinear")) target.filter = VIVE_SWS_BILINEAR;
            else if (!strcmp(mode, "bicubic")) target.filter = VIVE_SWS_BICUBIC;
            else return usage();
        } else if ((!strcmp(s, "-pixel_format") || !strcmp(s, "-pix_fmt")) && i + 1 < argc) {
            raw = argv[++i];
            if (!strcmp(raw, "gray8")) raw = "gray";
        } else if (!strcmp(s, "-c:v") && i + 1 < argc) {
            if (source) encoder = argv[++i]; else decoder = argv[++i];
        } else if (!strcmp(s, "-pred") && i + 1 < argc) {
            static const char *const names[] = {"none", "sub", "up", "avg", "paeth", "mixed"};
            const char *v = argv[++i];
            for (pred = 0; pred < sizeof names / sizeof *names; ++pred)
                if (!strcmp(v, names[pred]) || (v[0] == '0' + pred && !v[1])) break;
            if (pred == sizeof names / sizeof *names) return usage();
            explicit_pred = true;
        } else if (!strcmp(s, "-flags") && i + 1 < argc && !strcmp(argv[i+1], "+ildct")) {
            adam7 = true;
            ++i;
        }
        else if (!strcmp(s, "-frames:v") && i + 1 < argc) {
            char *end;
            const char *arg = argv[++i];
            if (*arg < '0' || *arg > '9') return usage();
            errno = 0;
            frames = strtoull(arg, &end, 10);
            if (*end || errno) return usage();
        }
        else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (source && !dest && (s[0] != '-' || !strcmp(s, "-"))) dest = s;
        else return usage();
    }
    if (!source || !dest || !from || !to) return usage();
    bool encode = !strcmp(from, "rawvideo") && image_format(to);
    if (!encode && !(image_format(from) && !strcmp(to, "rawvideo"))) return usage();
    const struct Netpbm *pnm = netpbm_codec(encoder);
    const struct PamFormat *pam = NULL;
    bool png = encode && encoder && !strcmp(encoder, "png");
    if ((explicit_pred || adam7) && !png) return usage();
    if (encode && (target.width || target.filter != VIVE_SWS_BICUBIC)) return usage();
    uint64_t bits = 0, layout = 0, row_bytes = 0;
    if (encode) {
        if (!im.width || !im.height || (decoder && strcmp(decoder, "rawvideo"))) return usage();
        if (png) {
            if (!png_output_layout(raw ? raw : "rgba", &layout)) return usage();
        } else if (pnm) {
            if (!raw || !strcmp(raw, pnm->narrow)) bits = pnm->kind == 4 ? 1 : 8;
            else if (pnm->wide && !strcmp(raw, pnm->wide)) bits = 16;
            else return usage();
        } else if (encoder && !strcmp(encoder, "pam")) {
            for (size_t i = 0; i < sizeof pam_formats / sizeof *pam_formats; ++i)
                if (!strcmp(raw ? raw : "rgba", pam_formats[i].name)) pam = &pam_formats[i];
            if (!pam) return usage();
        } else if ((encoder && strcmp(encoder, "qoi")) || (raw && strcmp(raw, "rgba"))) return usage();
    } else if (encoder && strcmp(encoder, "rawvideo")) return usage();
    struct Input in = { .file = !strcmp(source, "-") || !strcmp(source, "pipe:0") ? stdin : fopen(source, "rb") };
    if (!in.file) { perror(source); return 1; }
    if (!encode) {
        uint64_t count = !strcmp(from, "image2") && frames > 1 ? 1 : frames;
        int stream = pnm_stream_decode(in.file, dest, overwrite, decoder, raw, count, exit_on_error, target);
        if (stream != PNM_STREAM_OTHER) {
            if (in.file != stdin) fclose(in.file);
            return stream;
        }
    }
    bool ok = map_input(&in);
    if (ok && !encode) ok = image_decoder(decoder, &in, &im);
    if (ok && png) {
        ok = vive_png_encode_plan(in.base, in.size, im.width, im.height, layout, pred, adam7, &row_bytes);
    } else if (ok && encode && pnm) {
        ok = in.size <= SIZE_MAX - 64;
        if (ok) im.size = in.size + 64;
    } else if (ok && encode && pam) {
        /* PAM stores one byte per monochrome pixel, while raw monob packs eight. */
        unsigned bound = pam->maxval == 1 ? 8 : 1;
        ok = in.size <= (SIZE_MAX - 100) / bound;
        if (ok) im.size = 100 + in.size * bound;
    } else if (ok && encode) {
        ok = im.width <= SIZE_MAX / 4 / im.height;
        uint64_t pixels = im.width * im.height;
        ok = ok && pixels <= (SIZE_MAX-22) / 5 && in.size == pixels * 4;
        if (ok) im.size = 22 + pixels * 5;
    }
    uint8_t *data = NULL;
    if (ok && !png) {
        data = malloc(im.size);
        if (!data) ok = false;
        else if (!encode)
            ok = im.decode(in.base, in.size, data, im.size, &n) && n == im.size &&
                 vive_render_image(&data, &n, im.width, im.height, im.format, raw, target);
        else if (pnm) ok = vive_pnm_encode(in.base, in.size, data, im.size, pnm->kind, im.width, im.height, bits, &n);
        else if (pam) ok = vive_pam_encode(in.base, in.size, data, im.size, im.width, im.height,
                                            pam->depth, pam->maxval, &n);
        else ok = vive_qoi_encode(in.base, in.size, data, im.size, im.width, im.height, &n);
    }
    if (ok) {
        FILE *file = open_output(in.file, !strcmp(dest, "pipe:1") ? "-" : dest, overwrite);
        if (!file) { perror(dest); ok = false; }
        else {
            ok = frames == 0 || (png ? png_output(file, in.base, in.size, im.width, im.height, layout, pred, adam7)
                                     : write_bytes(file, data, (size_t)n));
            if (fclose(file)) ok = false;
        }
    }
    free(data);
    if (in.base) munmap((void *)in.base, in.size);
    if (in.file != stdin) fclose(in.file);
    if (!ok) fputs("invalid or unsupported image, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
