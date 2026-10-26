#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "flac_output.h"
#ifdef VIVE_WITH_ENCODE
#include "encode/encode.h"
#endif
#ifdef VIVE_WITH_REMUX
#include "remux/host.h"
#endif

#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

enum { BLOCK = 32768 };

struct Audio {
    unsigned tag, channels, rate;
};

bool write_bytes(FILE *file, const void *data, size_t size) {
    return !size || fwrite(data, 1, size, file) == size;
}

FILE *open_output(FILE *input, const char *path, bool overwrite) {
    bool standard = !strcmp(path, "-");
    struct stat src, dst;
    if (fstat(fileno(input), &src)) return NULL;
    int fd = standard ? fileno(stdout) : open(path, O_WRONLY | O_CREAT | (overwrite ? 0 : O_EXCL), 0666);
    if (fd < 0) return NULL;
    if (fstat(fd, &dst)) goto failed;
    if ((!standard || S_ISREG(src.st_mode)) && src.st_dev == dst.st_dev && src.st_ino == dst.st_ino) {
        errno = EINVAL;
        goto failed;
    }
    if (standard) return stdout;
    if (overwrite && S_ISREG(dst.st_mode) && ftruncate(fd, 0)) goto failed;
    FILE *out = fdopen(fd, "wb");
    if (out) return out;
failed:
    if (!standard) {
        int saved = errno;
        close(fd);
        errno = saved;
    }
    return NULL;
}

bool map_input(struct Input *in) {
    struct stat st;
    if (fstat(fileno(in->file), &st)) return false;
    if (!S_ISREG(st.st_mode)) {
        FILE *spool = tmpfile();
        if (!spool) return false;
        uint8_t block[BLOCK];
        size_t n;
        while ((n = fread(block, 1, sizeof block, in->file)) != 0) {
            if (!write_bytes(spool, block, n)) break;
        }
        bool copied = n == 0 && !ferror(in->file) && !fflush(spool);
        if (in->file != stdin) fclose(in->file);
        in->file = spool;
        if (!copied || fstat(fileno(spool), &st)) return false;
    }
    if (st.st_size < 0 || (uintmax_t)st.st_size > SIZE_MAX) return false;
    in->size = (size_t)st.st_size;
    if (!in->size) return true;
    void *mapped = mmap(NULL, in->size, PROT_READ, MAP_PRIVATE, fileno(in->file), 0);
    if (mapped == MAP_FAILED) return false;
    in->base = mapped;
    return true;
}

static unsigned format(const char *s) {
    if (!strcmp(s, "s16le") || !strcmp(s, "pcm_s16le")) return PCM;
    if (!strcmp(s, "s24be") || !strcmp(s, "pcm_s24be")) return S24BE;
    if (!strcmp(s, "s32le") || !strcmp(s, "pcm_s32le")) return S32LE;
    if (!strcmp(s, "alaw") || !strcmp(s, "pcm_alaw")) return ALAW;
    if (!strcmp(s, "mulaw") || !strcmp(s, "pcm_mulaw")) return MULAW;
    if (!strcmp(s, "flac")) return FLAC;
    return !strcmp(s, "wav") ? WAV : 0;
}

static unsigned width(unsigned tag) { return tag == PCM ? 2 : 1; }

uint32_t info_u32(const uint8_t *b) {
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

bool audio_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n) {
    uint8_t pcm[2 * BLOCK], encoded[BLOCK];
    uint64_t wrote;
    if (from != PCM) {
        Transform *decode = from == MULAW ? vive_decode_mulaw : vive_decode_alaw;
        if (!decode(src, n, pcm, sizeof pcm, &wrote) || wrote != 2 * n) return false;
        src = pcm;
        n = (size_t)wrote;
    }
    if (to == PCM) return write_bytes(output, src, n);
    Transform *encode = to == MULAW ? vive_encode_mulaw : vive_encode_alaw;
    if (!encode(src, n, encoded, sizeof encoded, &wrote) || wrote != n / 2) return false;
    return write_bytes(output, encoded, (size_t)wrote);
}

static bool pcm_blocks(FILE *output, unsigned to, const uint8_t *pcm, size_t size) {
    for (size_t i = 0; i < size;) {
        size_t n = size - i < BLOCK ? size - i : BLOCK;
        if (!audio_block(output, PCM, to, pcm + i, n)) return false;
        i += n;
    }
    return true;
}

static bool wav_header(FILE *out, struct Audio spec, unsigned tag, uint64_t bytes) {
    uint64_t n;
    uint8_t header[80];
    return vive_wav_header(header, sizeof header, tag, spec.channels, spec.rate, bytes, &n) &&
           write_bytes(out, header, (size_t)n);
}

// RIFF supplies packet boundaries. The Vive codec owns predictor state and sample counts.
bool audio_ima_packets(FILE *output, unsigned to, const uint8_t *src, size_t len,
                       uint32_t align, unsigned channels) {
    if (!len) return true;
    uint64_t capacity;
    if (!vive_ima_wav_pcm_bytes(align, align, channels, &capacity)) return false;
    uint8_t *pcm = malloc((size_t)capacity);
    if (!pcm) return false;
    bool ok = true;
    for (size_t pos = 0; ok && pos < len;) {
        size_t packet = len - pos < align ? len - pos : align;
        uint64_t used;
        ok = vive_decode_ima_wav_block(src + pos, packet, pcm, (size_t)capacity, channels, &used);
        if (ok) ok = pcm_blocks(output, to, pcm, (size_t)used);
        pos += packet;
    }
    free(pcm);
    return ok;
}

static bool flac_audio(struct Input *in, FILE *output, unsigned outfmt, unsigned to) {
    uint8_t info[16];
    uint64_t first, declared, samples = 0;
    if (!map_input(in) || !vive_flac_stream_info(in->base, in->size, info, sizeof info, &first) ||
        !vive_flac_total_samples(in->base, in->size, &declared)) return false;
    struct Audio spec = {PCM, info_u32(info), info_u32(info + 4)};
    uint32_t bps = info_u32(info + 8), max_block = info_u32(info + 12);
    size_t capacity = (size_t)max_block * spec.channels * 2;
    uint8_t *pcm = malloc(capacity);
    if (!pcm) return false;
    // A FLAC stream may omit its total sample count. A RIFF header needs the actual byte count.
    FILE *payload = outfmt == WAV ? tmpfile() : output;
    bool ok = payload != NULL;
    for (size_t pos = (size_t)first; ok && pos < in->size;) {
        uint64_t produced, consumed;
        ok = vive_flac_frame(in->base + pos, in->size - pos, pcm, capacity, spec.channels,
                             spec.rate, bps, max_block, &produced, &consumed);
        if (!ok) break;
        pos += (size_t)consumed;
        samples += produced / (2 * spec.channels);
        ok = (!declared || samples <= declared) && pcm_blocks(payload, to, pcm, (size_t)produced);
    }
    free(pcm);
    ok = ok && (!declared || samples == declared);
    if (outfmt == WAV && payload) {
        off_t size = ftello(payload);
        ok = ok && size >= 0 && fseeko(payload, 0, SEEK_SET) == 0 && wav_header(output, spec, to, (uint64_t)size);
        uint8_t buf[BLOCK];
        size_t n;
        while (ok && (n = fread(buf, 1, sizeof buf, payload))) ok = write_bytes(output, buf, n);
        ok = ok && !ferror(payload) && (!(size & 1) || fputc(0, output) != EOF);
        if (fclose(payload)) ok = false;
    }
    return ok;
}

static bool pcm24_audio(FILE *input, FILE *output, struct Audio spec) {
    uint8_t src[4 * 4096], dst[4 * 4096];
    unsigned width = spec.tag == S24BE ? 3 : 4;
    Transform *convert = spec.tag == S24BE ? vive_decode_s24be : vive_encode_s24be;
    size_t n;
    while ((n = fread(src, 1, width * 4096, input))) {
        uint64_t written;
        if (n % (width * spec.channels) || !convert(src, n, dst, sizeof dst, &written) ||
            !write_bytes(output, dst, (size_t)written)) return false;
    }
    return !ferror(input);
}

static bool audio(struct Input *in, FILE *output, struct Audio spec, unsigned outfmt, unsigned to) {
    if (spec.tag == WAV && outfmt != WAV && wav_stream_needed(in->file))
        return wav_stream_audio(in->file, output, to);
    if (outfmt == FLAC && spec.tag == PCM)
        return flac_output(in->file, output, spec.channels, spec.rate, NULL);
    if (spec.tag == S24BE || spec.tag == S32LE) return pcm24_audio(in->file, output, spec);
    if (spec.tag == FLAC) return flac_audio(in, output, outfmt, to);
    size_t len = 0, start = 0;
    bool mapped = spec.tag == WAV || outfmt == WAV;
    if (mapped) {
        if (!map_input(in)) return false;
        len = in->size;
        unsigned align = 0;
        if (spec.tag == WAV) {
            uint8_t info[24];
            uint64_t wrote;
            if (!vive_wav_demux(in->base, len, info, sizeof info, &wrote) || wrote != sizeof info) return false;
            spec.tag = info_u32(info); spec.channels = info_u32(info + 4); spec.rate = info_u32(info + 8);
            align = info_u32(info + 12);
            start = info_u32(info + 16); len = info_u32(info + 20);
            if (outfmt == FLAC) {
                uint64_t bytes = len;
                return spec.tag == PCM && !fseeko(in->file, (off_t)start, SEEK_SET) &&
                       flac_output(in->file, output, spec.channels, spec.rate, &bytes);
            }
        }
        uint64_t samples;
        if (spec.tag == IMA_WAV) {
            uint64_t pcm_bytes;
            if (!vive_ima_wav_pcm_bytes(len, align, spec.channels, &pcm_bytes)) return false;
            samples = pcm_bytes / 2;
        } else {
            if (len % (width(spec.tag) * spec.channels)) return false;
            samples = len / width(spec.tag);
        }
        if (outfmt == WAV) {
            if (samples > UINT32_MAX / width(to)) return false;
            if (!wav_header(output, spec, to, samples * width(to))) return false;
        }
        if (spec.tag == IMA_WAV) {
            if (!audio_ima_packets(output, to, in->base + start, len, align, spec.channels)) return false;
        } else {
            for (size_t pos = 0; pos < len;) {
                size_t n = len - pos < BLOCK ? len - pos : BLOCK;
                if (!audio_block(output, spec.tag, to, in->base + start + pos, n)) return false;
                pos += n;
            }
        }
        if (outfmt == WAV && ((samples * width(to)) & 1)) return fputc(0, output) != EOF;
        return true;
    }
    uint8_t src[BLOCK];
    size_t n;
    while ((n = fread(src, 1, sizeof src, in->file)) != 0) {
        if (n % (width(spec.tag) * spec.channels) || !audio_block(output, spec.tag, to, src, n)) return false;
    }
    return !ferror(in->file);
}

static unsigned number(const char *s) {
    char *end;
    errno = 0;
    unsigned long x = strtoul(s, &end, 10);
    return !*s || *end || errno || x > UINT32_MAX ? 0 : (unsigned)x;
}

static int usage(void) {
    fprintf(stderr, "usage: vive-ffmpeg [-y] -f wav|flac|s16le|alaw|mulaw|s24be|s32le [-ar RATE] [-ac 1|2] -i INPUT "
                    "-f wav|flac|s16le|alaw|mulaw|s24be|s32le [-c:a CODEC] OUTPUT\n");
    return 2;
}

int main(int argc, char **argv) {
#ifdef VIVE_WITH_ENCODE
    if (encode_requested(argc, argv)) return encode_command(argc, argv);
#endif
#ifdef VIVE_WITH_REMUX
    if (remux_requested(argc, argv)) return remux_command(argc, argv);
#endif
#ifdef VIVE_WITH_TRANSCODE
    if (transcode_requested(argc, argv)) return transcode_command(argc, argv);
#endif
#ifdef VIVE_WITH_VIDEO
    for (int i = 1; i + 1 < argc; ++i)
        if (!strcmp(argv[i], "-f") && !strcmp(argv[i+1], "yuv4mpegpipe")) return video_stream_command(argc, argv);
    for (int i = 1; i + 1 < argc; ++i)
        if (!strcmp(argv[i], "-f") && (!strcmp(argv[i+1], "rawvideo") ||
            !strcmp(argv[i+1], "image2pipe") || !strcmp(argv[i+1], "image2"))) return image_command(argc, argv);
#endif
    struct Audio in = {WAV, 1, 44100};
    const char *source = NULL, *dest = NULL;
    unsigned outfmt = 0, codec = 0;
    bool overwrite = false;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y")) { overwrite = true; continue; }
        if (!strcmp(s, "-f") && i + 1 < argc) {
            unsigned f = format(argv[++i]);
            if (!f) return usage();
            if (source) outfmt = f; else in.tag = f;
        } else if (!strcmp(s, "-i") && i + 1 < argc && !source) source = argv[++i];
        else if (!strcmp(s, "-ar") && !source && i + 1 < argc) in.rate = number(argv[++i]);
        else if (!strcmp(s, "-ac") && !source && i + 1 < argc) in.channels = number(argv[++i]);
        else if (!strcmp(s, "-c:a") && source && i + 1 < argc) {
            codec = format(argv[++i]);
            if (!codec || codec == WAV) return usage();
        } else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (source && !dest && (s[0] != '-' || !strcmp(s, "-"))) dest = s;
        else return usage();
    }
    if (!source || !dest || !outfmt || !in.rate || (in.channels != 1 && in.channels != 2)) return usage();
    unsigned to = codec ? codec : outfmt == WAV ? PCM : outfmt;
    if (outfmt != WAV && to != outfmt) return usage();
    if ((outfmt == FLAC && in.tag != PCM && in.tag != WAV) || (to == FLAC && outfmt != FLAC)) return usage();
    if ((in.tag == S24BE || in.tag == S32LE || to == S24BE || to == S32LE) &&
        !((in.tag == S24BE && outfmt == S32LE) || (in.tag == S32LE && outfmt == S24BE))) return usage();
    struct Input input = { .file = !strcmp(source, "-") ? stdin : fopen(source, "rb") };
    if (!input.file) { perror(source); return 1; }
    FILE *output = open_output(input.file, dest, overwrite);
    if (!output) { perror(dest); return 1; }
    bool ok = audio(&input, output, in, outfmt, to);
    if (input.base) munmap((void *)input.base, input.size);
    if (input.file != stdin) fclose(input.file);
    if (fclose(output)) ok = false;
    if (!ok) fputs("invalid or unsupported input, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
