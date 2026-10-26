/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "flac_output.h"
#include "media.h"

#include <errno.h>
#include <fcntl.h>
#include <sys/types.h>
#include <unistd.h>

/* A verbatim frame adds at most a 15-byte header, one subframe header per
   channel and a 2-byte CRC. The largest metadata prefix has a 5-digit mask. */
enum { SAMPLES = 4096, FRAME_OVERHEAD = 25, HEADER_BYTES = 103, MD5_STATE = 88 };

bool vive_flac_encode_frame_bits(const uint8_t *, size_t, uint8_t *, size_t,
                                 uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *);
bool vive_flac_output_pcm(uint8_t *, size_t, uint64_t, uint64_t *);
bool vive_flac_output_header(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t,
                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_md5_init(uint8_t *, size_t, uint64_t *);
bool vive_md5_update(uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);
bool vive_md5_final(uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static bool header(FILE *file, const uint8_t digest[16], unsigned channels, unsigned rate,
                   unsigned bits, uint64_t layout, uint64_t smallest, uint64_t largest, uint64_t samples)
{
    uint8_t bytes[HEADER_BYTES];
    uint64_t written;
    return vive_flac_output_header(bytes, sizeof bytes, digest, 16, channels, rate, bits, layout, SAMPLES,
                                   smallest, largest, samples, &written) &&
           write_bytes(file, bytes, (size_t)written);
}

bool flac_output(FILE *input, FILE *output, unsigned format, unsigned channels,
                 unsigned rate, uint64_t channel_mask, const uint64_t *byte_limit)
{
    unsigned bits;
    switch (format) {
    case U8: bits = 8; break;
    case PCM: bits = 16; break;
    case S24LE: case S24BE: bits = 24; break;
    case S32LE: bits = 32; break;
    default: return false;
    }
    if (channels < 1 || channels > 8)
        return false;
    const size_t stride = channels * (bits / 8), block = SAMPLES * stride;
    uint64_t remaining = byte_limit ? *byte_limit : 0;
    if (byte_limit && remaining % stride)
        return false;

    off_t start = ftello(output);
    if (start < 0 && errno != ESPIPE)
        return false;
    int flags = fcntl(fileno(output), F_GETFL);
    if (flags < 0)
        return false;
    bool seekable = start >= 0 && !(flags & O_APPEND);
    uint8_t pcm[block], packet[block + FRAME_OVERHEAD], context[MD5_STATE], digest[16] = {0};
    uint64_t count, total = 0, smallest = 0, largest = 0, index = 0;
    if (seekable && (!vive_md5_init(context, sizeof context, &count) || count != sizeof context))
        return false;
    if (!header(output, digest, channels, rate, bits, channel_mask, 0, 0, 0) ||
        (!seekable && fflush(output)))
        return false;
    while (!byte_limit || remaining) {
        size_t want = byte_limit && remaining < block ? (size_t)remaining : block;
        size_t bytes = fread(pcm, 1, want, input);
        if (ferror(input) || (byte_limit && bytes != want) || bytes % stride)
            return false;
        if (!bytes)
            break;
        if ((format == U8 || format == S24BE) &&
            (!vive_flac_output_pcm(pcm, bytes, bits, &count) || count != bytes))
            return false;
        const size_t samples = bytes / stride;
        if (seekable && samples > UINT64_C(0xfffffffff) - total)
            return false;
        uint64_t consumed, produced;
        if (!vive_flac_encode_frame_bits(pcm, bytes, packet, sizeof packet, channels, rate, bits,
                                         samples, index, &consumed, &produced) ||
            consumed != bytes || !produced || produced > sizeof packet)
            return false;
        if (seekable && (!vive_md5_update(context, sizeof context, pcm, bytes, &count) || count != bytes))
            return false;
        if (!write_bytes(output, packet, (size_t)produced) || (!seekable && fflush(output)))
            return false;
        if (!smallest || produced < smallest)
            smallest = produced;
        if (produced > largest)
            largest = produced;
        total += samples;
        ++index;
        if (byte_limit)
            remaining -= bytes;
    }
    if (!seekable)
        return true;
    off_t end = ftello(output);
    return end >= 0 && vive_md5_final(context, sizeof context, digest, sizeof digest, &count) &&
           count == sizeof digest && !fseeko(output, start, SEEK_SET) &&
           header(output, digest, channels, rate, bits, channel_mask, smallest, largest, total) &&
           !fseeko(output, end, SEEK_SET);
}
