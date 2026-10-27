/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "wave/info.h"
#include "wav_stream.h"
#include "flac_output.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_wav_container_start(const uint8_t *, size_t, uint64_t, uint64_t*, uint64_t*);
bool vive_wav_ds64_size(const uint8_t *, size_t, uint64_t*);
bool vive_wav_ds64(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t*, uint64_t*, uint64_t*, uint64_t*);
bool vive_wav_validate_table(const uint8_t *, size_t, uint64_t *);
bool vive_wav_table_done(const uint8_t *, size_t, uint64_t *);
bool vive_wav_stream_step(const uint8_t *, size_t, uint8_t*, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                          uint64_t, uint64_t*, uint64_t*, uint64_t*, uint64_t*, uint64_t*);
bool vive_wav_wire_audio(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                         uint64_t*, uint64_t*);
bool vive_wav_stream_frames(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t*, uint64_t*, uint64_t*);
bool vive_wav_format_layout(const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t*, uint64_t*, uint64_t*, uint64_t*, uint64_t*);
bool vive_wav_rifx_format(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                          uint64_t*, uint64_t*, uint64_t*, uint64_t*, uint64_t*);
bool vive_wav_swap_pcm(const uint8_t*, size_t, uint8_t*, size_t, uint64_t, uint64_t*);

enum { SKIP, FORMAT, DATA, END, SAVE, DRAIN_EOF };
enum { RIFF, RF64, BW64, RIFX };
struct WaveChunks {
    uint64_t kind, strict, left, data, samples;
    uint8_t *table;
    size_t table_size;
};

bool wav_stream_needed(FILE *input) {
    struct stat st;
    if (fstat(fileno(input), &st) || !S_ISREG(st.st_mode)) return true;
    uint8_t header[12];
    uint64_t kind, left;
    return pread(fileno(input), header, sizeof header, 0) == sizeof header &&
           vive_wav_container_start(header, sizeof header, 0, &kind, &left) &&
           (kind == RIFF || kind == RIFX) && left == UINT64_MAX;
}

static bool drain(FILE *input, uint64_t bytes, FILE *save) {
    uint8_t buf[8192];
    while (bytes) {
        size_t n = bytes < sizeof buf ? (size_t)bytes : sizeof buf;
        if (fread(buf, 1, n, input) != n || (save && !write_bytes(save, buf, n))) return false;
        bytes -= n;
    }
    return true;
}

static bool read_ds64(FILE *input, struct WaveChunks *w) {
    uint8_t header[8], prefix[28];
    uint64_t size, rows, checked;
    if (fread(header, 1, sizeof header, input) != sizeof header ||
        !vive_wav_ds64_size(header, sizeof header, &size)) return false;
    size_t n = size < sizeof prefix ? (size_t)size : sizeof prefix;
    if (fread(prefix, 1, n, input) != n ||
        !vive_wav_ds64(prefix, n, size, w->strict, &w->left, &w->data, &w->samples, &rows)) return false;
    if (rows > SIZE_MAX / 12) return false;
    w->table_size = (size_t)rows * 12;
    if (!w->strict)
        return drain(input, size - n + (size & 1), NULL);
    if (w->table_size) {
        w->table = malloc(w->table_size);
        if (!w->table || fread(w->table, 1, w->table_size, input) != w->table_size ||
            !vive_wav_validate_table(w->table, w->table_size, &checked)) return false;
    }
    return drain(input, size - n - w->table_size + (size & 1), NULL);
}

static bool read_format(FILE *input, uint64_t length, const struct WaveChunks *w, struct WaveStreamInfo *f) {
    /* The parser also recognizes the two-byte Cool Edit marker after a
       40-byte extensible header. Other trailing bytes are drained below. */
    uint8_t prefix[42];
    size_t n = length < sizeof prefix ? (size_t)length : sizeof prefix;
    if (fread(prefix, 1, n, input) != n) return false;
    bool ok = w->kind == RIFX
        ? vive_wav_rifx_format(prefix, n, 0, length, w->strict, &f->tag, &f->channels, &f->rate, &f->align, &f->mask)
        : vive_wav_format_layout(prefix, n, 0, length, &f->tag, &f->channels, &f->rate, &f->align, &f->mask);
    return ok && drain(input, length - n, NULL);
}

static bool linear(FILE *input, FILE *output, unsigned from, unsigned to, uint64_t unit, uint64_t left, uint64_t swap_bits, bool soft_eof, unsigned gain) {
    bool published = false;
    uint8_t buf[8192], swapped[sizeof buf];
    uint64_t held = 0;
    for (;;) {
        size_t want = sizeof buf - (size_t)held;
        if (left < want) want = (size_t)left;
        ssize_t n = read(fileno(input), buf + held, want);
        if (n < 0 && errno == EINTR) continue;
        if (n == 0 && soft_eof) return !held || published;
        uint64_t ready, carry, next;
        if (n < 0 || !vive_wav_stream_frames(unit, left, held, (uint64_t)n, &ready, &carry, &next))
            return false;
        if (!n) return true;
        const uint8_t *data = buf;
        if (ready && swap_bits) {
            uint64_t wrote;
            if (!vive_wav_swap_pcm(buf, (size_t)ready, swapped, sizeof swapped, swap_bits, &wrote))
                return false;
            data = swapped;
        }
        if (ready) {
            if (!audio_gain_block(output, from, to, data, (size_t)ready, gain) || fflush(output)) return false;
            published = true;
        }
        memmove(buf, buf + ready, (size_t)carry);
        held = carry;
        left = next;
    }
}

static bool payload(FILE *input, FILE *output, unsigned to, const struct WaveStreamInfo *f,
                    uint64_t wire, const struct WaveChunks *w, unsigned gain) {
    uint64_t unit, length;
    if (!vive_wav_wire_audio(w->kind, w->strict, w->samples, f->tag, f->channels, f->align,
                             wire, &length, &unit)) return false;
    unsigned from = wav_source_format((unsigned)f->tag, (unsigned)f->channels, (unsigned)f->align);
    if (gain != VOLUME_UNITY && from != PCM && from != ALAW && from != MULAW) return false;
    uint64_t swap_bits = w->strict && w->kind == RIFX && f->tag == PCM ? 8 * f->align / f->channels : 0;
    bool soft = !w->strict && (w->kind == RF64 || w->kind == BW64) && f->tag == PCM;
    if (to == FLAC) {
        FILE *source = input;
        if (swap_bits || soft) {
            source = tmpfile();
            if (!source) return false;
            if (!linear(input, source, from, from, unit, soft ? wire : length, swap_bits, soft, VOLUME_UNITY) ||
                fseeko(source, 0, SEEK_SET)) {
                fclose(source);
                return false;
            }
        }
        bool ok = flac_output(source, output, from, (unsigned)f->channels, (unsigned)f->rate,
                              f->mask, soft || length == UINT64_MAX ? NULL : &length);
        if (source != input && fclose(source)) ok = false;
        return ok && (soft || drain(input, wire - length, NULL));
    }
    if (f->tag != IMA_WAV)
        return linear(input, output, from, to, unit, soft ? wire : length, swap_bits, soft, gain) &&
               (soft || drain(input, wire - length, NULL));
    uint8_t *packet = malloc((size_t)f->align);
    if (!packet) return false;
    bool ok = true;
    while (ok && length) {
        size_t n = (size_t)(length < f->align ? length : f->align);
        ok = fread(packet, 1, n, input) == n &&
             audio_ima_packets(output, to, packet, n, (uint32_t)f->align, (unsigned)f->channels);
        length -= n;
    }
    free(packet);
    return ok;
}

static bool wave_audio(FILE *input, const struct WaveSink *sink, struct WaveStreamInfo *info, uint64_t strict) {
    bool (*begin)(void *, const struct WaveStreamInfo *) = sink->begin;
    /* Exact framing matters for pipes handed on to another reader: stdio must
       not read ahead past a finite RIFF, even if more bytes are already ready. */
    uint8_t header[12];
    struct WaveChunks w = { .strict = strict };
    uint64_t seen = 0, saved_length = 0;
    if (setvbuf(input, NULL, _IONBF, 0) || fread(header, 1, sizeof header, input) != sizeof header ||
        !vive_wav_container_start(header, sizeof header, strict, &w.kind, &w.left)) return false;
    struct WaveStreamInfo f = {0};
    FILE *saved = NULL;
    bool ok = (w.kind != RF64 && w.kind != BW64) || read_ds64(input, &w);
    while (ok) {
        uint64_t action, length, pad, next, flags;
        size_t n = w.left ? fread(header, 1, 8, input) : 0;
        if (ferror(input) || !vive_wav_stream_step(header, n, w.table, w.strict ? w.table_size : 0,
            w.kind, strict, w.left, seen, w.data, &action, &length, &pad, &next, &flags)) {
            ok = false;
            break;
        }
        if (action == END) {
            uint64_t checked;
            ok = !strict || vive_wav_table_done(w.table, w.table_size, &checked);
            break;
        }
        if (action == FORMAT) {
            ok = read_format(input, length, &w, &f);
            if (ok && saved) {
                ok = (!begin || begin(sink->context, &f)) && !fseeko(saved, 0, SEEK_SET) &&
                     payload(saved, sink->file, sink->codec, &f, saved_length, &w, sink->gain);
                begin = NULL;
            }
        } else if (action == DATA) {
            ok = (!begin || begin(sink->context, &f)) &&
                 payload(input, sink->file, sink->codec, &f, length, &w, sink->gain);
            begin = NULL;
        } else if (action == SAVE) {
            /* Only an out-of-order finite data chunk needs replay until fmt is known. */
            saved = tmpfile();
            saved_length = length;
            ok = saved && drain(input, length, saved);
        } else if (action == DRAIN_EOF) {
            uint8_t discarded[8192];
            while (fread(discarded, 1, sizeof discarded, input)) {}
            ok = !ferror(input);
        } else if (sink->tags && !(seen & DATA) && length >= 4 && !memcmp(header, "LIST", 4)) {
            uint8_t kind[4];
            ok = fread(kind, 1, 4, input) == 4;
            if (ok && !memcmp(kind, "INFO", 4)) {
                size_t n = (size_t)(length - 4);
                uint8_t *list = n ? malloc(n) : NULL;
                ok = !n || (list && fread(list, 1, n, input) == n && wave_tags_collect(sink->tags, list, n, 0, n));
                free(list);
            } else if (ok) ok = drain(input, length - 4, NULL);
        } else {
            ok = drain(input, length, NULL);
        }
        if (ok && pad) {
            if (!strict && (w.kind == RF64 || w.kind == BW64) && action == DATA)
                ok = fgetc(input) != EOF || !ferror(input);
            else
                ok = drain(input, pad, NULL);
        }
        w.left = next;
        seen = flags;
    }
    free(w.table);
    if (saved && fclose(saved)) ok = false;
    if (ok && info) *info = f;
    return ok;
}


bool wav_stream_audio(FILE *input, const struct WaveSink *sink, struct WaveStreamInfo *info) {
    return wave_audio(input, sink, info, 0);
}

bool wav_strict_stream_audio(FILE *input, FILE *output, unsigned to, struct WaveStreamInfo *info) {
    struct WaveSink sink = { .file = output, .codec = to, .gain = VOLUME_UNITY };
    return wave_audio(input, &sink, info, 1);
}
