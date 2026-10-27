/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "reader.h"
#include "checked.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

static bool advance(FILE *f, uint64_t amount)
{
    uint8_t scratch[8192];
    while (amount) {
        size_t chunk = amount < sizeof scratch ? (size_t)amount : sizeof scratch;
        if (fread(scratch, 1, chunk, f) != chunk) return false;
        amount -= chunk;
    }
    return true;
}

static int by_position(const void *a, const void *b)
{
    const struct MovPacket *left = a, *right = b;
    return (left->position > right->position) - (left->position < right->position);
}

static bool send_bytes(struct MovFile *m, struct MovPacket p, const uint8_t *bytes,
                       size_t got, MovSink *sink, void *ctx)
{
    if (got < p.size) {
        m->media_warning = "partial media packet";
        if (!got || m->strict) return true;
        p.size = got;
        p.corrupt = true;
    }
    if (p.fragment_cts) {
        int64_t shift = m->track[p.stream].shift;
        if (p.pts > INT64_MAX - shift) return false;
        p.pts += shift;
    }
    return !sink || sink(ctx, m, &p, bytes);
}

static bool deliver(FILE *f, struct MovFile *m, struct MovPacket p, MovSink *sink, void *ctx)
{
    uint8_t *bytes = malloc(p.size ? (size_t)p.size : 1);
    if (!bytes) return false;
    size_t got = fread(bytes, 1, (size_t)p.size, f);
    bool ok = !ferror(f) && send_bytes(m, p, bytes, got, sink, ctx);
    free(bytes);
    return ok;
}

static bool in_media(const struct MovFile *m, const struct MovPacket *p)
{
    size_t lo = 0, hi = m->spans;
    while (lo < hi) {
        size_t mid = lo + (hi-lo)/2;
        if (m->media[mid].end <= p->position) lo = mid+1;
        else hi = mid;
    }
    return lo < m->spans && p->position >= m->media[lo].start &&
           p->size <= m->media[lo].end-p->position;
}

bool mov_read_indexed(FILE *f, struct MovFile *m, const struct MovPacket *p, MovSink *sink, void *ctx)
{
    return m->seekable && in_media(m, p) && !fseeko(f, (off_t)p->position, SEEK_SET) &&
           deliver(f, m, *p, sink, ctx);
}

static const char *indexed(FILE *f, struct MovFile *m, MovSink *sink, void *ctx)
{
    size_t head[MOV_TRACKS], tail[MOV_TRACKS];
    size_t *next = m->packets ? malloc(m->packets * sizeof *next) : NULL;
    if (m->packets && !next) return "cannot allocate packet cursors";
    for (size_t st = 0; st < m->tracks; ++st) head[st] = SIZE_MAX;
    for (size_t i = 0; i < m->packets; ++i) {
        size_t st = m->packet[i].stream;
        if (head[st] == SIZE_MAX) head[st] = i;
        else next[tail[st]] = i;
        next[i] = SIZE_MAX;
        tail[st] = i;
    }
    const char *err = NULL;
    for (size_t k = 0; k < m->packets; ++k) {
        size_t best = SIZE_MAX;
        int64_t best_dts = 0;
        for (size_t st = 0; st < m->tracks; ++st) {
            size_t i = head[st];
            uint64_t scaled;
            if (i == SIZE_MAX) continue;
            if (!vive_av_rescale_rnd((uint64_t)m->packet[i].dts, 1000000, m->track[st].scale, 5, &scaled)) {
                err = "timestamp outside index";
                break;
            }
            int64_t dts = (int64_t)scaled;
            uint64_t gap = dts > best_dts ? scaled - (uint64_t)best_dts : (uint64_t)best_dts - scaled;
            if (best == SIZE_MAX || (gap <= 1000000 ? m->packet[i].position < m->packet[best].position : dts < best_dts)) {
                best = i;
                best_dts = dts;
            }
        }
        if (err) break;
        const struct MovPacket *p = &m->packet[best];
        head[p->stream] = next[best];
        if (!mov_read_indexed(f, m, p, sink, ctx)) {
            err = "unavailable media packet";
            break;
        }
        if (m->media_warning) break;
    }
    free(next);
    return err;
}

const char *mov_read(FILE *f, struct MovFile *m, MovBegin *begin, MovSink *sink, void *ctx)
{
    uint64_t position = 0, file_end = INT64_MAX;
    size_t cap = 0, emitted = 0;
    uint8_t *early = NULL;
    size_t early_size = 0;
    const char *err = NULL;
    m->seekable = !fseeko(f, 0, SEEK_END);
    if (m->seekable) {
        off_t end = ftello(f);
        if (end < 0 || fseeko(f, 0, SEEK_SET)) return "cannot size input";
        file_end = (uint64_t)end;
    }
    while (!err && !m->media_warning && position < file_end) {
        uint8_t header[16];
        size_t got = fread(header, 1, 8, f);
        if (!got && feof(f)) break;
        if (got != 8) { err = "truncated box header"; break; }
        uint32_t short_size;
        mov_field((struct MovView){header, 8}, 0, &short_size);
        if (short_size == 1) {
            if (fread(header+8, 1, 8, f) != 8) { err = "truncated extended size"; break; }
            got = 16;
        }
        uint64_t tag, head, total;
        uint64_t left = !short_size && m->seekable ? file_end-position : INT64_MAX-position;
        if (!vive_mov_box(header, got, left, &tag, &head, &total)) {
            err = "invalid top-level box length"; break;
        }
        uint64_t start = position+head, end = position+total, length = total-head;
        if (tag == MOV_TAG('m','d','a','t') && (m->seekable || !m->moov)) {
            if (m->spans == cap) {
                size_t new_cap = cap ? cap*2 : 8;
                struct MovExtent *v = realloc(m->media, new_cap*sizeof *v);
                if (!v) { err = "cannot allocate media extents"; break; }
                m->media = v; cap = new_cap;
            }
            m->media[m->spans++] = (struct MovExtent){start, end};
        }
        if (tag == MOV_TAG('m','o','o','v') || tag == MOV_TAG('m','o','o','f')) {
            if (length > 256 * 1024 * 1024) { err = "metadata box exceeds reader limit"; break; }
            uint8_t *body = malloc(length ? (size_t)length : 1);
            if (!body || fread(body, 1, (size_t)length, f) != length) {
                free(body); err = "unavailable metadata"; break;
            }
            if (tag == MOV_TAG('m','o','o','v')) {
                if (m->moov) { free(body); err = "duplicate movie"; break; }
                m->moov = body;
                m->moov_size = length;
                err = mov_movie(m);
                if (!err && begin && !begin(ctx, m)) err = "output refused movie header";
            } else {
                err = m->moov ? mov_fragment(m, (struct MovView){body, length}, position) : "fragment before movie";
                free(body);
            }
            if (!m->seekable && !err && m->packets > emitted) {
                qsort(m->packet+emitted, m->packets-emitted, sizeof *m->packet, by_position);
                while (emitted < m->packets && m->packet[emitted].position < position) {
                    struct MovPacket *p = &m->packet[emitted];
                    if (!in_media(m, p)) { err = "sample outside media data"; break; }
                    if (end > 32768 || p->position+p->size > early_size) {
                        m->media_warning = "partial file: media precedes movie on pipe";
                        break;
                    }
                    if (!send_bytes(m, *p, early+p->position, (size_t)p->size, sink, ctx)) {
                        err = "output refused cached packet"; break;
                    }
                    ++emitted;
                }
                if (emitted == m->packets) emitted = m->packets = 0;
            }
        } else if (m->seekable) {
            if (tag != MOV_TAG('m','d','a','t') && end > file_end) { err = "truncated top-level box"; break; }
            if (fseeko(f, (off_t)end, SEEK_SET)) { err = "cannot skip atom"; break; }
        } else {
            uint64_t cursor = start;
            if (tag == MOV_TAG('m','d','a','t')) {
                if (!m->moov && end <= 32768) {
                    uint8_t *v = realloc(early, (size_t)end);
                    if (!v) { err = "cannot allocate pipe lookback"; break; }
                    early = v;
                    if (fread(early+start, 1, (size_t)length, f) != length) {
                        err = "truncated leading media"; break;
                    }
                    early_size = end;
                    cursor = end;
                }
                for (; emitted < m->packets; ++emitted) {
                    struct MovPacket *p = &m->packet[emitted];
                    if (p->position >= end) break;
                    if (p->position < cursor || p->size > end-p->position) {
                        err = "sample outside media data"; break;
                    }
                    if (!advance(f, p->position-cursor) || !deliver(f, m, *p, sink, ctx)) {
                        err = "unavailable media packet"; break;
                    }
                    if (m->media_warning) break;
                    cursor = p->position+p->size;
                }
                if (emitted == m->packets) emitted = m->packets = 0;
            }
            if (err || m->media_warning) break;
            if (!short_size) {
                if (emitted != m->packets) err = "packet beyond final media box";
                break;
            }
            if (!advance(f, end-cursor)) { err = "truncated top-level box"; break; }
        }
        position = end;
    }
    if (!err && !m->moov) err = "movie header not found";
    if (!err && !m->media_warning && !m->seekable && emitted != m->packets) err = "media unavailable on pipe";
    if (!err && m->seekable && sink) err = indexed(f, m, sink, ctx);
    free(early);
    return err;
}

void mov_clear(struct MovFile *m)
{
    free(m->packet);
    free(m->media);
    free(m->moov);
    *m = (struct MovFile){0};
}

const struct MovPacket *mov_seek(const struct MovFile *m, size_t stream, int64_t tick)
{
    if (!m->seekable || stream >= m->tracks) return NULL;
    const struct MovTrack *t = &m->track[stream];
    tick = tick < INT64_MIN + t->shift ? INT64_MIN : tick - t->shift;
    if (t->codec == MOV_AVC)
        tick = tick < INT64_MIN + t->media_start ? INT64_MIN : tick - t->media_start;
    const struct MovPacket *first = NULL, *best = NULL;
    for (size_t i = 0; i < m->packets; ++i) {
        const struct MovPacket *p = &m->packet[i];
        if (p->stream != stream || !p->key) continue;
        if (!first) first = p;
        if (p->dts <= tick && (!best || p->dts > best->dts)) best = p;
    }
    if (!best) best = first;
    return best && in_media(m, best) ? best : NULL;
}
