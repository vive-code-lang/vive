#define _POSIX_C_SOURCE 200809L
#include "stream.h"
#include "codec.h"
#include "../pam/codec.h"
#include "../swscale/image_buffer.h"

#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

struct Buffer {
    uint8_t *data;
    size_t start, end, capacity;
    bool eof;
};

struct Frame {
    uint64_t kind, width, height, bytes, consumed;
    const char *format;
};

static ssize_t read_some(int fd, void *dst, size_t n) {
    ssize_t got;
    do got = read(fd, dst, n); while (got < 0 && errno == EINTR);
    return got;
}

/* Compact only when another read is required. The next image may already be
 * present in the same read. One extra byte can close an INT_MAX plain packet. */
static bool fill(FILE *input, struct Buffer *b) {
    const size_t maximum = (size_t)INT_MAX + 1;
    size_t size = b->end - b->start;
    if (size && b->start) memmove(b->data, b->data+b->start, size);
    b->start = 0;
    b->end = size;
    if (size == b->capacity) {
        if (size == maximum) return false;
        size_t capacity = !size ? 32768 : size > maximum/2 ? maximum : size*2;
        uint8_t *data = realloc(b->data, capacity);
        if (!data) return false;
        b->data = data;
        b->capacity = capacity;
    }
    size_t room = b->capacity - size;
    ssize_t got = read_some(fileno(input), b->data+size, room < 32768 ? room : 32768);
    if (got < 0) return false;
    b->end += (size_t)got;
    b->eof = got == 0;
    return true;
}

static const char *layout(uint64_t kind, uint64_t depth, uint64_t maxval) {
    if (kind != 7) {
        if (kind == 1 || kind == 4) return "monow";
        if (kind == 2 || kind == 5) return maxval <= 255 ? "gray" : "gray16be";
        return maxval <= 255 ? "rgb24" : "rgb48be";
    }
    if (depth == 1 && maxval == 1) return "monob";
    static const char *const narrow[] = { "gray", "ya8", "rgb24", "rgba" };
    static const char *const wide[] = { "gray16be", "ya16be", "rgb48be", "rgba64be" };
    return (maxval <= 255 ? narrow : wide)[depth-1];
}

static const char *family(uint64_t kind) {
    static const char *const codecs[] = {"pbm","pgm","ppm"};
    return kind == 7 ? "pam" : codecs[(kind-1)%3];
}

/* PAM already has a complete-image checked reader. The family byte chooses
 * that reader and never supplies header, pixel or packet lengths from C. */
static bool probe(const uint8_t *src, size_t n, bool eof, struct Frame *frame, uint64_t *ready) {
    uint64_t maxval, raster, depth = 0;
    if (n >= 2 && src[0] == 'P' && src[1] == '7') {
        frame->kind = 7;
        *ready = vive_pam_info(src, n, &frame->width, &frame->height, &depth, &maxval,
                               &raster, &frame->bytes, &frame->consumed);
        if (!*ready) return !eof;
    } else {
        if (!vive_pnm_packet(src, n, eof, ready, &frame->kind, &frame->width, &frame->height,
                             &maxval, &raster, &frame->bytes, &frame->consumed)) return false;
        if (!*ready) return true;
    }
    frame->format = layout(frame->kind, depth, maxval);
    return true;
}

/* Rawvideo's output is a byte stream. Flush after each group so downstream
 * consumers can see a complete image before stdin reaches EOF. */
static bool repeat(FILE *out, const uint8_t *pixels, size_t bytes, uint64_t copies,
                   uint64_t limit, uint64_t *emitted) {
    while (copies-- && *emitted < limit) {
        if (!write_bytes(out,pixels,bytes)) return false;
        ++*emitted;
    }
    return !fflush(out);
}

int pnm_stream_decode(FILE *input, const char *dest, bool overwrite, const char *decoder,
                      const char *pixel_format, uint64_t frames, bool exit_on_error,
                      struct ViveImageTarget target) {
    if (decoder && strcmp(decoder,"pbm") && strcmp(decoder,"pgm") &&
        strcmp(decoder,"ppm") && strcmp(decoder,"pam")) return PNM_STREAM_OTHER;
    struct Buffer b = {0};
    if (!decoder) {
        /* The caller gives us a fresh FILE. Read a single byte directly so a
         * stdio fill cannot swallow pipe data needed by the descriptor loop. */
        uint8_t first;
        ssize_t n = read_some(fileno(input), &first, 1);
        if (n < 0) return 1;
        if (!n || first != 'P') {
            if (n && ungetc(first, input) == EOF) return 1;
            return PNM_STREAM_OTHER;
        }
        b.data = malloc(32768);
        if (!b.data) return 1;
        b.capacity = 32768;
        b.data[b.end++] = first;
    }

    FILE *out = NULL;
    uint8_t *pixels = NULL, *previous = NULL;
    uint64_t last_size = 0, previous_size = 0, emitted = 0, hist[3] = {0};
    struct Frame initial = {0}, current;
    uint64_t count = 0, errors = 0, last_errors = 0, recovering = 0, capacity = 0;
    bool dropped = false;
    int failure = 1;
    bool ok = false, tail = false;
    for (;;) {
        size_t size = b.end - b.start;
        if (!size && b.eof) {
            if (recovering) ++errors;
            uint64_t last, unused;
            ok = (count || errors) &&
                 vive_pnm_packet_cadence(1,count != 0,0,hist[0],hist[1],hist[2],&last,&unused) &&
                 (!out || repeat(out,pixels,(size_t)last_size,last,frames,&emitted));
            break;
        }
        if (!size) {
            if (!fill(input,&b)) break;
            continue;
        }
        const uint8_t *src = b.data+b.start;
        if (!count && decoder && size >= 2 && src[0] == 'P' && src[1] >= '1' && src[1] <= '7' &&
            strcmp(decoder,family((uint64_t)(src[1]-'0')))) break;
        uint64_t ready, skip;
        if (recovering || !probe(src,size,b.eof,&current,&ready)) {
            if (!recovering && count && vive_pnm_packet_tail(src,size,b.eof,tail,&skip)) {
                if (skip) {
                    b.start += (size_t)skip;
                    tail = true;
                } else if (!fill(input,&b)) break;
                continue;
            }
            if (exit_on_error) { failure = 183; break; }
            uint64_t next;
            if (!vive_pnm_packet_recover(src,size,b.eof,recovering,&next,&skip)) break;
            b.start += (size_t)skip;
            recovering = next;
            if (!recovering) ++errors;
            continue;
        }
        if (!ready) {
            if (!fill(input,&b)) break;
            continue;
        }
        if (!count) {
            initial = current;
            if (!target.width) {
                target.width = initial.width;
                target.height = initial.height;
            }
        }
        uint64_t gap = errors - last_errors;
        if (count && gap) {
            previous = pixels;
            previous_size = last_size;
            pixels = NULL;
            capacity = 0;
        }
        if (current.bytes > capacity) {
            uint8_t *larger = realloc(pixels,(size_t)current.bytes);
            if (!larger) break;
            pixels = larger;
            capacity = current.bytes;
        }
        uint64_t written, consumed;
        if (current.kind == 7) {
            if (!vive_pam_decode(src,size,pixels,(size_t)current.bytes,&written)) break;
        } else if (!vive_pnm_packet_decode(src,size,pixels,(size_t)current.bytes,b.eof,&written,&consumed) ||
                   consumed != current.consumed) break;
        if (written != current.bytes ||
            !vive_render_image(&pixels,&written,current.width,current.height,current.format,
                               pixel_format ? pixel_format : initial.format,target)) break;
        capacity = written;
        if (!out) {
            out = open_output(input,!strcmp(dest,"pipe:1") ? "-" : dest,overwrite);
            if (!out) { perror(dest); break; }
        }
        uint64_t old, fresh;
        if (!vive_pnm_packet_cadence(0,count != 0,gap,hist[0],hist[1],hist[2],&old,&fresh)) break;
        /* A gap beyond FFmpeg's duplication limit leaves its output clock
         * behind all later unit-spaced input timestamps in this profile. */
        if (!fresh) dropped = true;
        if (!dropped && ((old && !repeat(out,previous,(size_t)previous_size,old,frames,&emitted)) ||
                         !repeat(out,pixels,(size_t)written,fresh,frames,&emitted))) break;
        free(previous);
        previous = NULL;
        last_size = written;
        hist[2] = hist[1]; hist[1] = hist[0]; hist[0] = old;
        ++count;
        last_errors = errors;
        tail = false;
        if (emitted == frames) { ok = true; break; }
        b.start += (size_t)current.consumed;
    }
    /* FFmpeg's default max_error_rate is 2/3, i.e. errors > 2 * decoded.
     * Subtraction keeps the test exact for arbitrarily long streams. */
    if (ok && errors > count && errors-count > count) { ok = false; failure = 69; }
    if (out && fclose(out)) ok = false;
    free(previous);
    free(pixels);
    free(b.data);
    if (!ok) fputs("invalid or unsupported Netpbm packet, or media I/O failed\n",stderr);
    return ok ? 0 : failure;
}
