/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "media.h"
#include "wav_stream.h"
#include "flac_output.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_wav_stream_start(const uint8_t *, size_t, uint64_t *);
bool vive_wav_stream_chunk(const uint8_t *, size_t, uint64_t, uint64_t,
                           uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_wav_stream_extent(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_wav_stream_frames(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_wav_format_layout(const uint8_t *, size_t, uint64_t, uint64_t,
                            uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

enum { SKIP, FORMAT, DATA, END, SAVE };

bool wav_stream_needed(FILE *input) {
    struct stat st;
    if (fstat(fileno(input), &st) || !S_ISREG(st.st_mode)) return true;
    uint8_t header[12];
    uint64_t left;
    return pread(fileno(input), header, sizeof header, 0) == sizeof header &&
           vive_wav_stream_start(header, sizeof header, &left) && left == UINT64_MAX;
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

static bool read_format(FILE *input, uint64_t length, struct WaveStreamInfo *f) {
    /* The parser also recognizes the two-byte Cool Edit marker after a
       40-byte extensible header. Other trailing bytes are drained below. */
    uint8_t prefix[42];
    size_t n = length < sizeof prefix ? (size_t)length : sizeof prefix;
    return fread(prefix, 1, n, input) == n &&
           vive_wav_format_layout(prefix, n, 0, length, &f->tag, &f->channels, &f->rate, &f->align, &f->mask) &&
           drain(input, length - n, NULL);
}

static bool linear(FILE *input, FILE *output, unsigned from, unsigned to, uint64_t unit, uint64_t left) {
    uint8_t buf[8192];
    uint64_t held = 0;
    for (;;) {
        size_t want = sizeof buf - (size_t)held;
        if (left < want) want = (size_t)left;
        ssize_t n = read(fileno(input), buf + held, want);
        if (n < 0 && errno == EINTR) continue;
        uint64_t ready, carry, next;
        if (n < 0 || !vive_wav_stream_frames(unit, left, held, (uint64_t)n, &ready, &carry, &next))
            return false;
        if (!n) return true;
        if (ready && (!audio_block(output, from, to, buf, (size_t)ready) || fflush(output)))
            return false;
        memmove(buf, buf + ready, (size_t)carry);
        held = carry;
        left = next;
    }
}

static bool payload(FILE *input, FILE *output, unsigned to, const struct WaveStreamInfo *f, uint64_t length) {
    uint64_t unit;
    if (!vive_wav_stream_extent(f->tag, f->channels, f->align, length, &unit)) return false;
    unsigned from = wav_source_format((unsigned)f->tag, (unsigned)f->channels, (unsigned)f->align);
    if (to == FLAC)
        return from == PCM && flac_output(input, output, (unsigned)f->channels, (unsigned)f->rate,
                                           length == UINT64_MAX ? NULL : &length);
    if (f->tag != IMA_WAV)
        return linear(input, output, from, to, unit, length);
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

bool wav_stream_audio(FILE *input, FILE *output, unsigned to, struct WaveStreamInfo *info) {
    /* Exact framing matters for pipes handed on to another reader: stdio must
       not read ahead past a finite RIFF, even if more bytes are already ready. */
    uint8_t header[12];
    uint64_t left, seen = 0, saved_length = 0;
    if (setvbuf(input, NULL, _IONBF, 0) || fread(header, 1, sizeof header, input) != sizeof header ||
        !vive_wav_stream_start(header, sizeof header, &left)) return false;
    struct WaveStreamInfo f = {0};
    FILE *saved = NULL;
    bool ok = true;
    while (ok) {
        uint64_t action, length, pad, next, flags;
        size_t n = left ? fread(header, 1, 8, input) : 0;
        if (ferror(input) || !vive_wav_stream_chunk(header, n, left, seen, &action, &length, &pad, &next, &flags)) {
            ok = false;
            break;
        }
        if (action == END) break;
        if (action == FORMAT) {
            ok = read_format(input, length, &f);
            if (ok && saved) {
                ok = !fseeko(saved, 0, SEEK_SET) && payload(saved, output, to, &f, saved_length);
            }
        } else if (action == DATA) {
            ok = payload(input, output, to, &f, length);
        } else if (action == SAVE) {
            /* Only an out-of-order finite data chunk needs replay until fmt is known. */
            saved = tmpfile();
            saved_length = length;
            ok = saved && drain(input, length, saved);
        } else {
            ok = drain(input, length, NULL);
        }
        if (ok && pad) ok = drain(input, pad, NULL);
        left = next;
        seen = flags;
    }
    if (saved && fclose(saved)) ok = false;
    if (ok && info) *info = f;
    return ok;
}
