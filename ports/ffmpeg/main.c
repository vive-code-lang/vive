#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "wave/info.h"
#include "aiff/aiff.h"
#include "flac_output.h"
#include "flac_stream.h"
#ifdef VIVE_WITH_FIXED_MPA
#include "mpaudio/fixed_command.h"
#endif
#include "ogg/command.h"
#ifdef VIVE_WITH_MPA_CLIENT
#include "mpaudio/command.h"
#endif
#ifdef VIVE_WITH_VIDEO
#include "apng/command.h"
#include "avi/avi.h"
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
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

enum { BLOCK = 32768 };

struct Audio {
    unsigned tag, channels, rate;
    int64_t channel_mask;  // -1 requests the default layout for a raw source.
    struct WaveTags *tags;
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

bool audio_gain_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n, unsigned gain) {
    enum { SAMPLES = 4096 };
    const unsigned in_bytes = width(from), out_bytes = width(to);
    if (!in_bytes || !out_bytes || n % in_bytes) return false;
    if (from == to && !companded(from) && gain == VOLUME_UNITY) return write_bytes(output, src, n);
    const unsigned decoded = companded(from) ? PCM : from == S24BE ? S32LE : from;
    const unsigned packed = companded(to) ? PCM : to == S24BE ? S32LE : to;
    if (gain != VOLUME_UNITY && decoded != PCM) return false;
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
        if (gain != VOLUME_UNITY) {
            if (!decode) {
                memcpy(a, data, bytes);
                data = a;
                dst = b;
            }
            if (!vive_volume_s16le(a, bytes, gain, &used) || used != bytes) return false;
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

bool audio_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n) {
    return audio_gain_block(output, from, to, src, n, VOLUME_UNITY);
}

enum { RF64_DEFAULT = -1, RF64_NEVER, RF64_ALWAYS, RF64_AUTO };

static bool open_wave(FILE *file, struct Audio spec, unsigned to, int rf64) {
    // The original finite S16/G.711 command profile also accepts sized stdout.
    if (rf64 == RF64_DEFAULT && (companded(to) || (spec.channels <= 2 && to == PCM &&
        (spec.tag == PCM || companded(spec.tag) || spec.tag == IMA_WAV)))) return false;
    struct stat st;
    return file == stdout || (!fstat(fileno(file), &st) && !S_ISREG(st.st_mode));
}

static bool wav_header(FILE *out, struct Audio spec, unsigned to, uint64_t bytes, int rf64) {
    const unsigned tag = companded(to) ? to : PCM;
    uint64_t n;
    uint8_t header[116];
    return vive_wav_cli_header(header, sizeof header, rf64 < 0 ? RF64_NEVER : rf64, tag,
                               spec.channels, spec.rate, width(to) * 8,
                               (uint64_t)spec.channel_mask, bytes, &n) &&
           wave_tags_write(out, header, (size_t)n, spec.tags);
}

static bool wav_padding(FILE *out, uint64_t bytes) {
    uint64_t pad;
    return vive_wav_ffmpeg_pad(bytes, &pad) && (!pad || fputc(0, out) != EOF);
}

// Deferred WAVE output publishes only after decoding has supplied the actual byte count.
static bool finish_wave(FILE *output, FILE *payload, struct Audio spec, unsigned to, int rf64) {
    off_t size = ftello(payload);
    bool streamed = open_wave(output, spec, to, rf64);
    if (size < 0 || fseeko(payload, 0, SEEK_SET) ||
        !wav_header(output, spec, to, streamed ? UINT64_MAX : (uint64_t)size, rf64)) return false;
    uint8_t buf[BLOCK];
    size_t n;
    while ((n = fread(buf, 1, sizeof buf, payload)))
        if (!write_bytes(output, buf, n)) return false;
    return !ferror(payload) && (streamed || wav_padding(output, (uint64_t)size));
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

static bool flac_audio(struct Input *in, FILE *output, unsigned outfmt, unsigned to, int rf64) {
    struct FlacReader reader;
    if (!flac_reader_open(&reader, in->file)) return false;
    struct Audio spec = {reader.bps <= 16 ? PCM : S32LE, (unsigned)reader.channels,
                         (unsigned)reader.rate, (int64_t)reader.mask};
    FILE *payload = outfmt == WAV ? tmpfile() : output;
    struct stat st;
    bool flush_frames = outfmt != WAV && !fstat(fileno(output), &st) && S_ISFIFO(st.st_mode);
    bool ok = payload != NULL;
    while (ok) {
        const uint8_t *pcm;
        size_t bytes;
        ok = flac_reader_frame(&reader, &pcm, &bytes);
        if (!ok || !bytes) break;
        ok = audio_block(payload, spec.tag, to, pcm, bytes) && (!flush_frames || !fflush(payload));
    }
    flac_reader_close(&reader);
    if (outfmt == WAV && payload) {
        if (ok) ok = finish_wave(output, payload, spec, to, rf64);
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

struct WaveMux {
    FILE *file;
    struct Audio spec;
    unsigned codec;
    int rf64;
    bool open;
    off_t data_at;
};

static bool begin_filtered_wave(void *context, const struct WaveStreamInfo *info) {
    struct WaveMux *mux = context;
    mux->spec.tag = wav_source_format(info->tag, info->channels, info->align);
    mux->spec.channels = (unsigned)info->channels;
    mux->spec.rate = (unsigned)info->rate;
    mux->spec.channel_mask = info->mask ? (int64_t)info->mask : -1;
    mux->open = open_wave(mux->file, mux->spec, mux->codec, mux->rf64);
    if (!wav_header(mux->file, mux->spec, mux->codec, mux->open ? UINT64_MAX : 0, mux->rf64)) return false;
    if (mux->open) return !fflush(mux->file);
    mux->data_at = ftello(mux->file);
    return mux->data_at >= 0;
}

static bool filtered_wave_stream(FILE *input, struct WaveSink *sink, struct Audio spec, int rf64) {
    struct WaveMux mux = { .file = sink->file, .spec = spec, .codec = sink->codec, .rf64 = rf64 };
    sink->begin = begin_filtered_wave;
    sink->context = &mux;
    if (!wav_stream_audio(input, sink, NULL)) return false;
    if (mux.open) return true;
    off_t end = ftello(mux.file);
    if (end < mux.data_at) return false;
    uint64_t bytes = (uint64_t)(end - mux.data_at);
    return wav_padding(mux.file, bytes) && !fseeko(mux.file, 0, SEEK_SET) &&
           wav_header(mux.file, mux.spec, mux.codec, bytes, rf64) && !fseeko(mux.file, 0, SEEK_END);
}

static bool audio(struct Input *in, FILE *output, struct Audio spec, unsigned outfmt, unsigned to, int rf64, unsigned gain) {
    if (spec.tag == WAV && wav_stream_needed(in->file)) {
        struct WaveSink sink = { .file = output, .codec = to, .gain = gain, .tags = spec.tags };
        if (outfmt != WAV) return wav_stream_audio(in->file, &sink, NULL);
        if (spec.tags) return filtered_wave_stream(in->file, &sink, spec, rf64);
        FILE *payload = tmpfile();
        if (!payload) return false;
        struct WaveStreamInfo info;
        sink.file = payload;
        bool ok = wav_stream_audio(in->file, &sink, &info);
        if (ok) {
            spec = (struct Audio){wav_source_format(info.tag, info.channels, info.align),
                                  (unsigned)info.channels, (unsigned)info.rate,
                                  info.mask ? (int64_t)info.mask : -1, spec.tags};
            ok = finish_wave(output, payload, spec, to, rf64);
        }
        if (fclose(payload)) ok = false;
        return ok;
    }
    if (outfmt == FLAC && spec.tag != WAV)
        return flac_output(in->file, output, spec.tag, spec.channels, spec.rate,
                           spec.channel_mask < 0 ? 0 : (uint64_t)spec.channel_mask, NULL);
    if (spec.tag == FLAC) return flac_audio(in, output, outfmt, to, rf64);
    if (outfmt == WAV && spec.tag != WAV && open_wave(output, spec, to, rf64))
        return wav_header(output, spec, to, UINT64_MAX, rf64) && !fflush(output) &&
               raw_audio(in->file, output, spec, to);
    size_t len = 0, start = 0;
    bool mapped = spec.tag == WAV || outfmt == WAV;
    if (mapped) {
        if (!map_input(in)) return false;
        len = in->size;
        unsigned align = 0;
        if (spec.tag == WAV) {
            uint64_t tag, channels, rate, block, mask, offset, bytes, big;
            if (!vive_wav_ffmpeg_audio_info(in->base, len, &tag, &channels, &rate, &block,
                                            &mask, &offset, &bytes, &big)) return false;
            spec.channels = (unsigned)channels; spec.rate = (unsigned)rate;
            align = (unsigned)block;
            spec.tag = wav_source_format((unsigned)tag, spec.channels, align);
            spec.channel_mask = mask ? (int64_t)mask : -1;
            if (!spec.tag || (gain != VOLUME_UNITY && spec.tag != PCM && !companded(spec.tag))) return false;
            start = (size_t)offset; len = (size_t)bytes;
            if (spec.tags && !wave_tags_file(spec.tags, in->base, in->size, offset, bytes)) return false;
            if (outfmt == FLAC) {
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
        bool streamed = outfmt == WAV && open_wave(output, spec, to, rf64);
        if (outfmt == WAV) {
            if (samples > UINT64_MAX / width(to)) return false;
            if (!wav_header(output, spec, to, streamed ? UINT64_MAX : samples * width(to), rf64)) return false;
        }
        if (spec.tag == IMA_WAV) {
            if (!audio_ima_packets(output, to, in->base + start, len, align, spec.channels)) return false;
        } else if (len && !audio_gain_block(output, spec.tag, to, in->base + start, len, gain)) {
            return false;
        }
        return outfmt != WAV || streamed || wav_padding(output, samples * width(to));
    }
    return raw_audio(in->file, output, spec, to);
}

static unsigned number(const char *s) {
    char *end;
    errno = 0;
    unsigned long x = strtoul(s, &end, 10);
    return !*s || *end || errno || x > UINT32_MAX ? 0 : (unsigned)x;
}

static bool fixed_volume(const char *filter, unsigned *gain) {
    if (strncmp(filter, "volume=", 7)) return false;
    const char *number = filter + 7;
    if (!strncmp(number, "volume=", 7)) number += 7;
    char *end;
    double factor = strtod(number, &end);
    if (end == number || strcmp(end, ":precision=fixed")) return false;
    double rounded = factor * 256.0 + 0.5;
    if (!(factor >= 0 && rounded < (double)INT_MAX + 1)) return false;
    *gain = (unsigned)rounded;
    return true;
}

static int usage(void) {
    fprintf(stderr, "usage: vive-ffmpeg [-y] -f wav|flac|u8|s16le|s24le|s24be|s32le|alaw|mulaw [-ar RATE] [-ac CHANNELS] -i INPUT "
                    "[-af volume=GAIN:precision=fixed] -f wav|flac|u8|s16le|s24le|s24be|s32le|alaw|mulaw [-c:a CODEC] [-rf64 never|auto|always] OUTPUT\n");
    return 2;
}

int main(int argc, char **argv) {
#ifdef VIVE_WITH_FIXED_MPA
    if (mpa_fixed_command_requested(argc, argv)) return mpa_fixed_command(argc, argv);
#endif
    if (vive_ogg_requested(argc, argv)) return vive_ogg_command(argc, argv);
#ifdef VIVE_WITH_MPA_CLIENT
    if (mpa_command_requested(argc, argv)) return mpa_command(argc, argv);
#endif
    if (vive_aiff_requested(argc, argv)) return vive_aiff_command(argc, argv);
#ifdef VIVE_WITH_VIDEO
    if (vive_avi_requested(argc, argv)) return vive_avi_command(argc, argv);
    if (apng_command_requested(argc, argv)) return image_command(argc, argv);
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
    int rf64 = RF64_DEFAULT;
    unsigned gain = VOLUME_UNITY;
    bool overwrite = false, filtered = false, bitexact = false;
    for (int i = 1; i < argc; ++i) {
        const char *s = argv[i];
        if (!strcmp(s, "-y")) { overwrite = true; continue; }
        if (!strcmp(s, "-bitexact")) { bitexact = true; continue; }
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
        } else if ((!strcmp(s, "-af") || !strcmp(s, "-filter:a")) && source && i + 1 < argc) {
            if (!fixed_volume(argv[++i], &gain)) return usage();
            filtered = true;
        } else if (!strcmp(s, "-rf64") && source && i + 1 < argc) {
            const char *mode = argv[++i];
            if (!strcmp(mode, "never") || !strcmp(mode, "0")) rf64 = RF64_NEVER;
            else if (!strcmp(mode, "always") || !strcmp(mode, "1")) rf64 = RF64_ALWAYS;
            else if (!strcmp(mode, "auto") || !strcmp(mode, "-1")) rf64 = RF64_AUTO;
            else return usage();
        } else if ((!strcmp(s, "-v") || !strcmp(s, "-loglevel")) && i + 1 < argc && !strcmp(argv[i+1], "error")) ++i;
        else if (source && !dest && (s[0] != '-' || !strcmp(s, "-"))) dest = s;
        else return usage();
    }
    if (!source || !dest || !outfmt || !in.rate || !in.channels || in.channels > 8) return usage();
    unsigned to = codec ? codec : outfmt == WAV ? PCM : outfmt;
    if (filtered) {
        if (in.tag != WAV || outfmt != WAV || (to != PCM && !companded(to))) return usage();
        if (rf64 == RF64_DEFAULT) rf64 = RF64_NEVER;
    }
    if (!strcmp(source, "pipe:0")) source = "-";
    if (!strcmp(dest, "pipe:1")) dest = "-";
    if (outfmt != WAV && (to != outfmt || rf64 != RF64_DEFAULT)) return usage();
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
    struct WaveTags tags = { .bitexact = bitexact };
    if (filtered) in.tags = &tags;
    bool ok = audio(&input, output, in, outfmt, to, rf64, gain);
    wave_tags_free(&tags);
    if (input.base) munmap((void *)input.base, input.size);
    if (input.file != stdin) fclose(input.file);
    if (fclose(output)) ok = false;
    if (!ok) fputs("invalid or unsupported input, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
