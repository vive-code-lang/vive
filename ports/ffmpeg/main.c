#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "standalone/command.h"
#include "fftools/argv.h"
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

unsigned wav_source_format(unsigned tag, unsigned channels, unsigned align) {
    uint64_t format;
    return vive_ff_wave_source(tag, channels, align, &format) ? (unsigned)format : 0;
}

uint32_t info_u32(const uint8_t *b) {
    return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

bool ff_cli_write_audio(uint64_t sink, const uint8_t *data, size_t size) {
    return write_bytes((FILE *)(uintptr_t)sink, data, size);
}

static bool convert_audio(FILE *output, unsigned from, unsigned to, const uint8_t *src,
                          size_t n, unsigned gain, uint8_t *pcm, size_t capacity,
                          unsigned align, unsigned channels) {
    uint8_t a[4 * 4096], b[sizeof a];
    return vive_ff_audio_write((uintptr_t)output, src, n, a, sizeof a, b, sizeof b,
                               pcm, capacity, from, to, gain, align, channels);
}

bool audio_gain_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n, unsigned gain) {
    return convert_audio(output, from, to, src, n, gain, NULL, 0, 0, 0);
}

bool audio_block(FILE *output, unsigned from, unsigned to, const uint8_t *src, size_t n) {
    return audio_gain_block(output, from, to, src, n, VOLUME_UNITY);
}

static bool stream_output(FILE *file) {
    struct stat st;
    return file == stdout || (!fstat(fileno(file), &st) && !S_ISREG(st.st_mode));
}

static bool open_wave(FILE *file, struct Audio spec, unsigned to, uint64_t rf64) {
    uint64_t open;
    return vive_ff_wave_open(spec.tag, spec.channels, to, rf64, stream_output(file), &open) && open;
}

static bool wav_header(FILE *out, struct Audio spec, unsigned to, uint64_t bytes, uint64_t rf64) {
    uint64_t n;
    uint8_t header[116];
    return vive_ff_wave_header(header, sizeof header, rf64, to, spec.channels, spec.rate,
                               (uint64_t)spec.channel_mask, bytes, &n) &&
           wave_tags_write(out, header, (size_t)n, spec.tags);
}

static bool wav_padding(FILE *out, uint64_t bytes) {
    uint64_t pad;
    return vive_wav_ffmpeg_pad(bytes, &pad) && (!pad || fputc(0, out) != EOF);
}

// Deferred WAVE output publishes only after decoding has supplied the actual byte count.
static bool finish_wave(FILE *output, FILE *payload, struct Audio spec, unsigned to, uint64_t rf64) {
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
    bool ok = convert_audio(output, IMA_WAV, to, src, len, VOLUME_UNITY, pcm, (size_t)capacity, align, channels);
    free(pcm);
    return ok;
}

static bool flac_audio(struct Input *in, FILE *output, unsigned outfmt, unsigned to, uint64_t rf64) {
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
    uint64_t frame;
    if (!vive_ff_audio_frame(spec.tag, spec.channels, &frame)) return false;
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
    uint64_t rf64;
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

static bool filtered_wave_stream(FILE *input, struct WaveSink *sink, struct Audio spec, uint64_t rf64) {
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

static bool spool_wave(FILE *input, FILE *output, struct WaveSink *sink, struct Audio spec,
                       unsigned to, uint64_t rf64) {
    FILE *payload = tmpfile();
    if (!payload) return false;
    struct WaveStreamInfo info;
    sink->file = payload;
    bool ok = wav_stream_audio(input, sink, &info);
    if (ok) {
        spec = (struct Audio){wav_source_format(info.tag, info.channels, info.align),
                              (unsigned)info.channels, (unsigned)info.rate,
                              info.mask ? (int64_t)info.mask : -1, spec.tags};
        ok = finish_wave(output, payload, spec, to, rf64);
    }
    if (fclose(payload)) ok = false;
    return ok;
}

static bool mapped_audio(struct Input *in, FILE *output, struct Audio spec, unsigned outfmt,
                         unsigned to, uint64_t rf64, unsigned gain) {
    if (!map_input(in)) return false;
    size_t len = in->size, start = 0;
    unsigned align = 0;
    if (spec.tag == WAV) {
        uint64_t tag, channels, rate, block, mask, offset, bytes, big;
        if (!vive_wav_ffmpeg_audio_info(in->base, len, &tag, &channels, &rate, &block,
                                        &mask, &offset, &bytes, &big)) return false;
        spec.channels = (unsigned)channels; spec.rate = (unsigned)rate;
        align = (unsigned)block;
        spec.tag = wav_source_format((unsigned)tag, spec.channels, align);
        spec.channel_mask = mask ? (int64_t)mask : -1;
        if (!spec.tag) return false;
        start = (size_t)offset; len = (size_t)bytes;
        if (spec.tags && !wave_tags_file(spec.tags, in->base, in->size, offset, bytes)) return false;
        if (outfmt == FLAC) {
            return !fseeko(in->file, (off_t)start, SEEK_SET) &&
                   flac_output(in->file, output, spec.tag, spec.channels, spec.rate, mask, &bytes);
        }
    }
    uint64_t output_bytes;
    if (!vive_ff_wave_payload(spec.tag, to, spec.channels, align, len, gain, &output_bytes)) return false;
    bool streamed = outfmt == WAV && open_wave(output, spec, to, rf64);
    if (outfmt == WAV && !wav_header(output, spec, to, streamed ? UINT64_MAX : output_bytes, rf64))
        return false;
    if (spec.tag == IMA_WAV) {
        if (!audio_ima_packets(output, to, in->base + start, len, align, spec.channels)) return false;
    } else if (len && !audio_gain_block(output, spec.tag, to, in->base + start, len, gain)) {
        return false;
    }
    return outfmt != WAV || streamed || wav_padding(output, output_bytes);
}

static bool audio(struct Input *in, FILE *output, struct Audio spec, unsigned outfmt,
                  unsigned to, uint64_t rf64, unsigned gain) {
    uint64_t route;
    if (!vive_ff_audio_route(spec.tag, outfmt, to, spec.channels, rf64, spec.tags != NULL,
                             spec.tag == WAV && wav_stream_needed(in->file),
                             outfmt == WAV && stream_output(output), &route)) return false;
    struct WaveSink sink = {.file = output, .codec = to, .gain = gain, .tags = spec.tags};
    switch ((enum FFAudioRoute)route) {
    case FF_READ_WAVE: return wav_stream_audio(in->file, &sink, NULL);
    case FF_FILTER_WAVE: return filtered_wave_stream(in->file, &sink, spec, rf64);
    case FF_SPOOL_WAVE: return spool_wave(in->file, output, &sink, spec, to, rf64);
    case FF_WRITE_FLAC: return flac_output(in->file, output, spec.tag, spec.channels, spec.rate,
                                           spec.channel_mask < 0 ? 0 : (uint64_t)spec.channel_mask, NULL);
    case FF_READ_FLAC: return flac_audio(in, output, outfmt, to, rf64);
    case FF_RAW_TO_STREAM_WAVE:
        return wav_header(output, spec, to, UINT64_MAX, rf64) && !fflush(output) &&
               raw_audio(in->file, output, spec, to);
    case FF_MAP_AUDIO: return mapped_audio(in, output, spec, outfmt, to, rf64, gain);
    case FF_RAW_AUDIO: return raw_audio(in->file, output, spec, to);
    }
    return false;
}

// Borrow a NUL-terminated argv field for libc's locale-aware floating parser.
bool ff_cli_parse_double(const uint8_t *data, size_t size, uint64_t *bits, uint64_t *consumed) {
    if (!size || data[size - 1]) return false;
    const char *text = (const char *)data;
    char *end;
    double value = strtod(text, &end);
    if (end == text) return false;
    memcpy(bits, &value, sizeof value);
    *consumed = (size_t)(end - text);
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
    struct FFViveArgs args;
    if (!ff_vive_pack_args(argc, argv, &args)) { perror("argv"); return 1; }
#ifdef VIVE_WITH_VIDEO
    uint64_t video;
    if (!vive_ff_cli_video(args.data, args.size, &video)) { free(args.data); return usage(); }
    if (video) {
        free(args.data);
        return video == 2 ? video_stream_command(argc, argv) : image_command(argc, argv);
    }
#endif
    uint64_t input_arg, output_arg, format, rate, channels, outfmt, to, rf64, gain, flags;
    bool parsed = vive_ff_audio_options(args.data, args.size, &input_arg, &output_arg, &format, &rate,
                                        &channels, &outfmt, &to, &rf64, &gain, &flags);
    free(args.data);
    if (!parsed) return usage();
    struct Audio in = {(unsigned)format, (unsigned)channels, (unsigned)rate, -1};
    const char *source = argv[input_arg], *dest = argv[output_arg];
    if (!strcmp(source, "pipe:0")) source = "-";
    if (!strcmp(dest, "pipe:1")) dest = "-";
    struct Input input = { .file = !strcmp(source, "-") ? stdin : fopen(source, "rb") };
    if (!input.file) { perror(source); return 1; }
    FILE *output = open_output(input.file, dest, flags & 1);
    if (!output) {
        perror(dest);
        if (input.file != stdin) fclose(input.file);
        return 1;
    }
    struct WaveTags tags = { .bitexact = (flags & 2) != 0 };
    if (flags & 4) in.tags = &tags;
    bool ok = audio(&input, output, in, outfmt, to, rf64, gain);
    wave_tags_free(&tags);
    if (input.base) munmap((void *)input.base, input.size);
    if (input.file != stdin) fclose(input.file);
    if (fclose(output)) ok = false;
    if (!ok) fputs("invalid or unsupported input, or media I/O failed\n", stderr);
    return ok ? 0 : 1;
}
