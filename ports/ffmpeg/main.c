#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "flac_output.h"
#ifdef VIVE_WITH_VIDEO
#include "matroska/command.h"
#endif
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
    int64_t channel_mask;  // -1 requests the default layout for a raw source.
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
    if (!strcmp(s, "u8") || !strcmp(s, "pcm_u8")) return U8;
    if (!strcmp(s, "s24le") || !strcmp(s, "pcm_s24le")) return S24LE;
    if (!strcmp(s, "s16le") || !strcmp(s, "pcm_s16le")) return PCM;
    if (!strcmp(s, "s24be") || !strcmp(s, "pcm_s24be")) return S24BE;
    if (!strcmp(s, "s32le") || !strcmp(s, "pcm_s32le")) return S32LE;
    if (!strcmp(s, "alaw") || !strcmp(s, "pcm_alaw")) return ALAW;
    if (!strcmp(s, "mulaw") || !strcmp(s, "pcm_mulaw")) return MULAW;
    if (!strcmp(s, "flac")) return FLAC;
    return !strcmp(s, "wav") ? WAV : 0;
}

static unsigned width(unsigned tag) {
    switch (tag) {
    case U8: case ALAW: case MULAW: return 1;
    case PCM: return 2;
    case S24LE: case S24BE: return 3;
    case S32LE: return 4;
    default: return 0;
    }
}

unsigned wav_source_format(unsigned wire_tag, unsigned channels, unsigned align) {
    if (wire_tag != PCM) return wire_tag;
    if (!channels || align % channels) return 0;
    switch (align / channels) {
    case 1: return U8;
    case 2: return PCM;
    case 3: return S24LE;
    case 4: return S32LE;
    default: return 0;
    }
}

static bool companded(unsigned tag) { return tag == ALAW || tag == MULAW; }

uint32_t info_u32(const uint8_t *b) {
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

bool audio_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n) {
    enum { SAMPLES = 4096 };
    const unsigned in_bytes = width(from), out_bytes = width(to);
    if (!in_bytes || !out_bytes || n % in_bytes) return false;
    if (from == to && !companded(from)) return write_bytes(output, src, n);
    const unsigned decoded = companded(from) ? PCM : from == S24BE ? S32LE : from;
    const unsigned packed = companded(to) ? PCM : to == S24BE ? S32LE : to;
    Transform *decode = from == MULAW ? vive_decode_mulaw : from == ALAW ? vive_decode_alaw :
                        from == S24BE ? vive_decode_s24be : NULL;
    Transform *encode = to == MULAW ? vive_encode_mulaw : to == ALAW ? vive_encode_alaw :
                        to == S24BE ? vive_encode_s24be : NULL;
    uint8_t a[4 * SAMPLES], b[4 * SAMPLES];
    while (n) {
        const size_t samples = n / in_bytes < SAMPLES ? n / in_bytes : SAMPLES;
        size_t bytes = samples * in_bytes;
        const uint8_t *data = src;
        uint8_t *dst = a;
        uint64_t used;
        if (decode) {
            if (!decode(data, bytes, dst, sizeof a, &used) || used != samples * width(decoded)) return false;
            data = dst;
            dst = b;
            bytes = (size_t)used;
        }
        if (decoded != packed) {
            if (!vive_wav_pcm_convert(data, bytes, dst, sizeof a, width(decoded) * 8,
                                      width(packed) * 8, &used) || used != samples * width(packed)) return false;
            data = dst;
            dst = dst == a ? b : a;
            bytes = (size_t)used;
        }
        if (encode) {
            if (!encode(data, bytes, dst, sizeof a, &used) || used != samples * out_bytes) return false;
            data = dst;
            bytes = (size_t)used;
        }
        if (!write_bytes(output, data, bytes)) return false;
        src += samples * in_bytes;
        n -= samples * in_bytes;
    }
    return true;
}

static bool open_wave(FILE *file, struct Audio spec, unsigned to) {
    // G.711 needs a finite fact count; legacy mono/stereo S16 pipes are sized too.
    if (companded(to)) return false;
    if (spec.channels <= 2 && to == PCM &&
        (spec.tag == PCM || companded(spec.tag) || spec.tag == IMA_WAV)) return false;
    struct stat st;
    return !fstat(fileno(file), &st) && !S_ISREG(st.st_mode);
}

static bool wav_header(FILE *out, struct Audio spec, unsigned to, uint64_t bytes) {
    const unsigned tag = companded(to) ? to : PCM;
    uint64_t n;
    uint8_t header[80];
    bool ok = spec.channel_mask < 0
        ? vive_wav_header_bits(header, sizeof header, tag, spec.channels, spec.rate, width(to) * 8, bytes, &n)
        : vive_wav_header_layout(header, sizeof header, tag, spec.channels, spec.rate, width(to) * 8,
                                 (uint64_t)spec.channel_mask, bytes, &n);
    return ok && write_bytes(out, header, (size_t)n);
}

// Deferred WAVE output publishes only after decoding has supplied the actual byte count.
static bool finish_wave(FILE *output, FILE *payload, struct Audio spec, unsigned to) {
    off_t size = ftello(payload);
    bool streamed = open_wave(output, spec, to);
    if (size < 0 || fseeko(payload, 0, SEEK_SET) ||
        !wav_header(output, spec, to, streamed ? UINT64_MAX : (uint64_t)size)) return false;
    uint8_t buf[BLOCK];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, payload)))
        if (!write_bytes(output, buf, n)) return false;
    return !ferror(payload) && (streamed || !(size & 1) || fputc(0, output) != EOF);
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
        if (ok) ok = audio_block(output, PCM, to, pcm, (size_t)used);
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
    uint32_t bps = info_u32(info + 8), max_block = info_u32(info + 12);
    struct Audio spec = {bps <= 16 ? PCM : S32LE, info_u32(info), info_u32(info + 4), -1};
    const size_t stride = spec.channels * width(spec.tag);
    if (outfmt == WAV) {
        uint64_t mask;
        if (!vive_flac_channel_mask(in->base, in->size, spec.channels, &mask)) return false;
        spec.channel_mask = (int64_t)mask;
    }
    size_t capacity = max_block * stride;
    uint8_t *pcm = malloc(capacity);
    if (!pcm) return false;
    // A FLAC stream may omit its total sample count. A RIFF header needs the actual byte count.
    FILE *payload = outfmt == WAV ? tmpfile() : output;
    bool ok = payload != NULL;
    for (size_t pos = (size_t)first; ok && pos < in->size;) {
        uint64_t produced, consumed;
        ok = vive_flac_frame(in->base + pos, in->size - pos, pcm, capacity, spec.channels,
                             spec.rate, bps, max_block, &produced, &consumed);
        ok = ok && consumed && consumed <= in->size - pos && !(produced % stride);
        if (!ok) break;
        pos += (size_t)consumed;
        samples += produced / stride;
        ok = (!declared || samples <= declared) && audio_block(payload, spec.tag, to, pcm, (size_t)produced);
    }
    free(pcm);
    ok = ok && (!declared || samples == declared);
    if (outfmt == WAV && payload) {
        ok = ok && finish_wave(output, payload, spec, to);
        if (fclose(payload)) ok = false;
    }
    return ok;
}

static bool raw_audio(FILE *input, FILE *output, struct Audio spec, unsigned to) {
    uint8_t buf[BLOCK];
    const size_t frame = width(spec.tag) * spec.channels;
    size_t held = 0;
    for (;;) {
        ssize_t n = read(fileno(input), buf + held, sizeof buf - held);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return !n && !held;
        size_t total = held + (size_t)n;
        held = total % frame;
        size_t complete = total - held;
        if (complete && (!audio_block(output, spec.tag, to, buf, complete) || fflush(output))) return false;
        memmove(buf, buf + complete, held);
    }
}

static bool audio(struct Input *in, FILE *output, struct Audio spec, unsigned outfmt, unsigned to) {
    if (spec.tag == WAV && wav_stream_needed(in->file)) {
        if (outfmt != WAV) return wav_stream_audio(in->file, output, to, NULL);
        FILE *payload = tmpfile();
        if (!payload) return false;
        struct WaveStreamInfo info;
        bool ok = wav_stream_audio(in->file, payload, to, &info);
        if (ok) {
            spec = (struct Audio){wav_source_format(info.tag, info.channels, info.align),
                                  (unsigned)info.channels, (unsigned)info.rate,
                                  info.mask ? (int64_t)info.mask : -1};
            ok = finish_wave(output, payload, spec, to);
        }
        if (fclose(payload)) ok = false;
        return ok;
    }
    if (outfmt == FLAC && spec.tag != WAV)
        return flac_output(in->file, output, spec.tag, spec.channels, spec.rate,
                           spec.channel_mask < 0 ? 0 : (uint64_t)spec.channel_mask, NULL);
    if (spec.tag == FLAC) return flac_audio(in, output, outfmt, to);
    if (outfmt == WAV && spec.tag != WAV && open_wave(output, spec, to))
        return wav_header(output, spec, to, UINT64_MAX) && !fflush(output) && raw_audio(in->file, output, spec, to);
    size_t len = 0, start = 0;
    bool mapped = spec.tag == WAV || outfmt == WAV;
    if (mapped) {
        if (!map_input(in)) return false;
        len = in->size;
        unsigned align = 0;
        if (spec.tag == WAV) {
            uint8_t info[28];
            uint64_t wrote;
            if (!vive_wav_demux(in->base, len, info, sizeof info, &wrote) || wrote != sizeof info) return false;
            spec.channels = info_u32(info + 4); spec.rate = info_u32(info + 8);
            align = info_u32(info + 12);
            spec.tag = wav_source_format(info_u32(info), spec.channels, align);
            uint32_t mask = info_u32(info + 24);
            spec.channel_mask = mask ? (int64_t)mask : -1;
            if (!spec.tag) return false;
            start = info_u32(info + 16); len = info_u32(info + 20);
            if (outfmt == FLAC) {
                uint64_t bytes = len;
                return !fseeko(in->file, (off_t)start, SEEK_SET) &&
                       flac_output(in->file, output, spec.tag, spec.channels, spec.rate, mask, &bytes);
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
        bool streamed = outfmt == WAV && open_wave(output, spec, to);
        if (outfmt == WAV) {
            if (!streamed && samples > UINT32_MAX / width(to)) return false;
            if (!wav_header(output, spec, to, streamed ? UINT64_MAX : samples * width(to))) return false;
        }
        if (spec.tag == IMA_WAV) {
            if (!audio_ima_packets(output, to, in->base + start, len, align, spec.channels)) return false;
        } else if (len && !audio_block(output, spec.tag, to, in->base + start, len)) {
            return false;
        }
        if (outfmt == WAV && !streamed && ((samples * width(to)) & 1)) return fputc(0, output) != EOF;
        return true;
    }
    return raw_audio(in->file, output, spec, to);
}

static unsigned number(const char *s) {
    char *end;
    errno = 0;
    unsigned long x = strtoul(s, &end, 10);
    return !*s || *end || errno || x > UINT32_MAX ? 0 : (unsigned)x;
}

static int usage(void) {
    fprintf(stderr, "usage: vive-ffmpeg [-y] -f wav|flac|u8|s16le|s24le|s24be|s32le|alaw|mulaw [-ar RATE] [-ac CHANNELS] -i INPUT "
                    "-f wav|flac|u8|s16le|s24le|s24be|s32le|alaw|mulaw [-c:a CODEC] OUTPUT\n");
    return 2;
}

int main(int argc, char **argv) {
#ifdef VIVE_WITH_VIDEO
    if (vive_matroska_copy_requested(argc, argv)) return vive_matroska_copy_command(argc, argv);
#endif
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
    struct Audio in = {WAV, 1, 44100, -1};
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
    if (!source || !dest || !outfmt || !in.rate || !in.channels || in.channels > 8) return usage();
    unsigned to = codec ? codec : outfmt == WAV ? PCM : outfmt;
    if (outfmt != WAV && to != outfmt) return usage();
    if (outfmt == FLAC && in.tag != WAV && (in.tag == ALAW || in.tag == MULAW || !width(in.tag))) return usage();
    if (outfmt == WAV && to == S24BE) return usage();
    struct Input input = { .file = !strcmp(source, "-") ? stdin : fopen(source, "rb") };
    if (!input.file) { perror(source); return 1; }
    FILE *output = open_output(input.file, dest, overwrite);
    if (!output) {
        perror(dest);
        if (input.file != stdin) fclose(input.file);
        return 1;
    }
    bool ok = audio(&input, output, in, outfmt, to);
    if (input.base) munmap((void *)input.base, input.size);
    if (input.file != stdin) fclose(input.file);
    if (fclose(output)) ok = false;
    if (!ok) fputs("invalid or unsupported input, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
