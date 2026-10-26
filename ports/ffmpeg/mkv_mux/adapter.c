/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "adapter.h"

#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <libavutil/mem.h>
#include <libavutil/random_seed.h>

/* These symbols are compiled from the ordinary Vive modules in this directory. */
extern bool vive_mkv_clock(uint64_t *);
extern bool vive_mkv_duration_hint(const uint8_t *, size_t, const uint8_t *, size_t,
                                   const uint8_t *, size_t, uint64_t *, uint64_t *);
extern bool vive_mkv_header(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                            uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                            uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *,
                            uint64_t *, uint64_t *, uint64_t *);
extern bool vive_mkv_tags(uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t,
                          const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
extern bool vive_mkv_duration_tag(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_mkv_cue_point(uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t,
                               uint64_t, uint64_t, uint64_t *);
extern bool vive_mkv_cues_prefix(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_mkv_seekhead(uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                              uint64_t, uint64_t, uint64_t *);
extern bool vive_mkv_cluster(uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
extern bool vive_mkv_block_prefix(uint8_t *, size_t, const uint64_t *, size_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_mkv_segment_patch(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_mkv_duration_patch(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_mkv_drain(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_mkv_finish(uint64_t, uint64_t *);

struct Queued {
    struct Queued *next;
    AVPacket packet;
};

struct Queue {
    struct Queued *head, *tail;
    uint64_t duration_pos, end;
};

struct CueChunk {
    struct CueChunk *next;
    size_t used;
    uint8_t bytes[4096];
};

struct Sink {
    AVIOContext *io;
    struct Queue streams[2];
    uint64_t segment, duration, base, cluster_size_pos, cluster_bytes, end;
    uint64_t seekhead, info, tracks, tags, cues, cluster_start, cue_bytes;
    struct CueChunk *first_cue, *last_cue;
    bool active, seekable, claimed, finished;
    int error;
};

struct Scope { struct Sink *sink; uint64_t ticket; };
static _Thread_local struct Scope current;
static _Atomic uint64_t last_ticket;

/* Issue once per foreign entry; refuse exhaustion rather than reusing an ID. */
static bool issue_ticket(uint64_t *ticket)
{
    uint64_t prior = atomic_load_explicit(&last_ticket, memory_order_relaxed);
    while (prior != UINT64_MAX) {
        if (atomic_compare_exchange_weak_explicit(&last_ticket, &prior, prior + 1,
                                                  memory_order_relaxed, memory_order_relaxed)) {
            *ticket = prior + 1;
            return true;
        }
    }
    return false;
}

bool vive_mkv_io_claim(uint64_t ticket, uint64_t *handle)
{
    struct Sink *s = current.sink;
    if (!s || !current.ticket || ticket != current.ticket || s->claimed || s->finished) return false;
    current.ticket = 0;
    s->claimed = true;
    *handle = (uintptr_t)s;
    return true;
}

bool vive_mkv_io_release(uint64_t handle, uint64_t terminal)
{
    struct Sink *s = current.sink;
    if (!s || handle != (uintptr_t)s || !s->claimed) return false;
    s->claimed = false;
    s->finished = terminal != 0;
    return true;
}

static int run_writer(struct Sink *s, bool finish)
{
    uint64_t ticket, completed;
    if (!issue_ticket(&ticket)) return AVERROR(EOVERFLOW);
    struct Scope saved = current;
    current = (struct Scope){s, ticket};
    bool ok = finish ? vive_mkv_finish(ticket, &completed) :
                       vive_mkv_drain(ticket, 0, 0, &completed);
    current = saved;
    return ok ? 0 : (s->error ? s->error : AVERROR_INVALIDDATA);
}

static bool write_bytes(struct Sink *s, const uint8_t *data, size_t size)
{
    while (size && s->io->error >= 0) {
        int chunk = size > INT_MAX ? INT_MAX : (int)size;
        avio_write(s->io, data, chunk);
        data += chunk;
        size -= chunk;
    }
    if (s->io->error < 0) s->error = s->io->error;
    return s->io->error >= 0;
}

static const char *tag_text(const AVDictionary *metadata, const char *name)
{
    const AVDictionaryEntry *entry = av_dict_get(metadata, name, NULL, 0);
    return entry ? entry->value : "";
}

static int write_tags(AVFormatContext *out, struct Sink *s)
{
    const char *global = tag_text(out->metadata, "encoder");
    const char *video = tag_text(out->streams[0]->metadata, "encoder");
    const char *audio = tag_text(out->streams[1]->metadata, "encoder");
    size_t g = strlen(global), v = strlen(video), a = strlen(audio);
    size_t capacity = 384 + g + v + a;
    uint64_t count, video_pos, audio_pos;
    int64_t start = avio_tell(s->io);
    if (start < 0) return (int)start;
    uint8_t *staging = av_malloc(capacity);
    if (!staging) return AVERROR(ENOMEM);
    bool encoded = vive_mkv_tags(staging, capacity, (const uint8_t *)global, g,
                                (const uint8_t *)video, v, (const uint8_t *)audio, a,
                                s->seekable, &count, &video_pos, &audio_pos);
    int rc = !encoded ? AVERROR_INVALIDDATA : !write_bytes(s, staging, count) ? s->error : 0;
    av_free(staging);
    if (rc == 0 && s->seekable) {
        s->tags = (uint64_t)start;
        s->streams[0].duration_pos = (uint64_t)start + video_pos;
        s->streams[1].duration_pos = (uint64_t)start + audio_pos;
    }
    return rc;
}

int vive_mkv_sink_open(AVFormatContext *out)
{
    AVStream *v = out->streams[0], *a = out->streams[1];
    AVCodecParameters *par = v->codecpar;
    uint64_t known, ticks, clock, written;
    uint8_t uid[16];
    int rc = av_random_bytes(uid, sizeof(uid));
    if (rc < 0) return rc;
    const char *global = tag_text(out->metadata, "DURATION");
    const char *video = tag_text(v->metadata, "DURATION");
    const char *audio = tag_text(a->metadata, "DURATION");
    if (!vive_mkv_clock(&clock) ||
        !vive_mkv_duration_hint((const uint8_t *)global, strlen(global),
                                (const uint8_t *)video, strlen(video),
                                (const uint8_t *)audio, strlen(audio), &known, &ticks))
        return AVERROR_INVALIDDATA;

    struct Sink *s = av_mallocz(sizeof(*s));
    if (!s) return AVERROR(ENOMEM);
    out->opaque = s;
    s->io = out->pb;
    s->seekable = !!(s->io->seekable & AVIO_SEEKABLE_NORMAL);
    v->time_base = a->time_base = (AVRational){1, (int)clock};

    size_t capacity = (size_t)par->extradata_size + 1024;
    uint8_t *staging = av_malloc(capacity);
    if (!staging) return AVERROR(ENOMEM);
    bool ok = vive_mkv_header(staging, capacity, uid, sizeof(uid), par->extradata,
                              par->extradata_size, par->width, par->height,
                              v->avg_frame_rate.num, v->avg_frame_rate.den, known, ticks,
                              s->seekable, 0, &written, &s->segment, &s->duration,
                              &s->seekhead, &s->info, &s->tracks);
    rc = !ok ? AVERROR_INVALIDDATA : !write_bytes(s, staging, written) ? s->error : 0;
    av_free(staging);
    return rc < 0 ? rc : write_tags(out, s);
}

bool vive_mkv_io_heads(uint64_t job, uint64_t *hv, uint64_t *ha, uint64_t *vd, uint64_t *ad,
              uint64_t *vlast, uint64_t *alast)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    const struct Queue *v = &s->streams[0], *a = &s->streams[1];
    *hv = v->head != NULL; *ha = a->head != NULL;
    *vd = v->head ? (uint64_t)v->head->packet.dts : 0;
    *ad = a->head ? (uint64_t)a->head->packet.dts : 0;
    *vlast = v->tail ? (uint64_t)v->tail->packet.dts : 0;
    *alast = a->tail ? (uint64_t)a->tail->packet.dts : 0;
    return true;
}

bool vive_mkv_io_state(uint64_t job, uint64_t track, uint64_t *active, uint64_t *base, uint64_t *bytes,
              uint64_t *seekable, uint64_t *prior, uint64_t *prior_track)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    *active = s->active; *base = s->base; *bytes = s->cluster_bytes;
    *seekable = s->seekable; *prior = s->end; *prior_track = s->streams[track-1].end;
    return true;
}

bool vive_mkv_io_take(uint64_t job, uint64_t track, uint64_t *handle, uint64_t *pts,
             uint64_t *size, uint64_t *key, uint64_t *duration)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    struct Queue *q = &s->streams[track - 1];
    struct Queued *n = q->head;
    if (!n) return false;
    q->head = n->next;
    if (!q->head) q->tail = NULL;
    n->next = NULL;
    *handle = (uintptr_t)n; *pts = (uint64_t)n->packet.pts; *size = n->packet.size;
    *key = !!(n->packet.flags & AV_PKT_FLAG_KEY);
    *duration = n->packet.duration > 0 ? (uint64_t)n->packet.duration : 0;
    return true;
}

bool vive_mkv_io_drop(uint64_t handle)
{
    struct Queued *n = (struct Queued *)(uintptr_t)handle;
    av_packet_unref(&n->packet);
    av_free(n);
    return true;
}

bool vive_mkv_io_cluster(uint64_t job, uint64_t base)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    uint8_t prefix[32];
    uint64_t count, size_at;
    int64_t start = avio_tell(s->io);
    if (start < 0) { s->error = (int)start; return false; }
    if (!vive_mkv_cluster(prefix, sizeof(prefix), base, &count, &size_at) ||
        !write_bytes(s, prefix, count)) return false;
    s->cluster_start = (uint64_t)start;
    s->cluster_size_pos = (uint64_t)start + size_at;
    s->base = base; s->cluster_bytes = count; s->active = true;
    return true;
}

bool vive_mkv_io_block(uint64_t job, uint64_t handle, uint64_t track, uint64_t pts,
              uint64_t base, uint64_t key, uint64_t size, uint64_t *block_at)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    struct Queued *n = (struct Queued *)(uintptr_t)handle;
    uint8_t prefix[32];
    uint64_t count;
    int64_t pos = avio_tell(s->io);
    if (pos < 0) s->error = (int)pos;
    bool ok = pos >= 0 && vive_mkv_block_prefix(prefix, sizeof(prefix), &size, 1, track, pts, base, key, 0, &count) &&
              write_bytes(s, prefix, count) && write_bytes(s, n->packet.data, n->packet.size);
    if (ok) {
        s->cluster_bytes += count + size;
        *block_at = (uint64_t)pos;
    }
    vive_mkv_io_drop(handle);
    return ok;
}

bool vive_mkv_io_duration(uint64_t job, uint64_t track, uint64_t track_ticks, uint64_t ticks)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    s->end = ticks;
    s->streams[track-1].end = track_ticks;
    return true;
}

bool vive_mkv_io_extent(uint64_t job, uint64_t *seek, uint64_t *endpos, uint64_t *segment,
               uint64_t *duration, uint64_t *ticks, uint64_t *cluster)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    int64_t end = avio_tell(s->io);
    if (end < 0) { s->error = (int)end; return false; }
    *seek = s->seekable; *endpos = (uint64_t)end;
    *segment = s->segment; *duration = s->duration; *ticks = s->end; *cluster = s->cluster_size_pos;
    return true;
}

bool vive_mkv_io_position(uint64_t job, uint64_t pos)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    int64_t rc = avio_seek(s->io, (int64_t)pos, SEEK_SET);
    if (rc < 0) s->error = (int)rc;
    return rc >= 0;
}

bool vive_mkv_io_patch_size(uint64_t job, uint64_t pos, uint64_t size)
{
    uint8_t bytes[8];
    uint64_t used;
    return vive_mkv_segment_patch(bytes, sizeof(bytes), size, &used) && vive_mkv_io_position(job, pos) &&
           write_bytes((struct Sink *)(uintptr_t)job, bytes, used);
}

bool vive_mkv_io_patch_duration(uint64_t job, uint64_t pos, uint64_t ticks)
{
    uint8_t bytes[11];
    uint64_t used;
    return vive_mkv_duration_patch(bytes, sizeof(bytes), ticks, &used) && vive_mkv_io_position(job, pos) &&
           write_bytes((struct Sink *)(uintptr_t)job, bytes, used);
}

bool vive_mkv_io_track_duration(uint64_t job, uint64_t track)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    struct Queue *q = &s->streams[track-1];
    uint8_t bytes[49];
    uint64_t used;
    return vive_mkv_duration_tag(bytes, sizeof(bytes), q->end, &used) &&
           vive_mkv_io_position(job, q->duration_pos) && write_bytes(s, bytes, used);
}

bool vive_mkv_io_append_cue(uint64_t job, uint64_t track, uint64_t pts, uint64_t block_at)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    uint8_t bytes[64];
    uint64_t count;
    if (!vive_mkv_cue_point(bytes, sizeof(bytes), track, pts, s->segment, s->cluster_start,
                            s->cluster_size_pos, block_at, &count)) return false;
    struct CueChunk *chunk = s->last_cue;
    if (!chunk || count > sizeof(chunk->bytes) - chunk->used) {
        struct CueChunk *next = av_malloc(sizeof(*next));
        if (!next) { s->error = AVERROR(ENOMEM); return false; }
        next->next = NULL;
        next->used = 0;
        if (chunk) chunk->next = next;
        else s->first_cue = next;
        s->last_cue = chunk = next;
    }
    memcpy(chunk->bytes + chunk->used, bytes, count);
    chunk->used += count;
    s->cue_bytes += count;
    return true;
}

bool vive_mkv_io_cue_size(uint64_t job, uint64_t *size)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    *size = s->cue_bytes;
    return true;
}

bool vive_mkv_io_write_cues(uint64_t job, uint64_t size)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    uint8_t prefix[12];
    uint64_t count;
    int64_t pos = avio_tell(s->io);
    if (pos < 0) { s->error = (int)pos; return false; }
    if (!vive_mkv_cues_prefix(prefix, sizeof(prefix), size, &count) ||
        !write_bytes(s, prefix, count)) return false;
    for (struct CueChunk *chunk = s->first_cue; chunk; chunk = chunk->next)
        if (!write_bytes(s, chunk->bytes, chunk->used)) return false;
    s->cues = (uint64_t)pos;
    return true;
}

bool vive_mkv_io_tell(uint64_t job, uint64_t *end)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    int64_t pos = avio_tell(s->io);
    if (pos < 0) { s->error = (int)pos; return false; }
    *end = (uint64_t)pos;
    return true;
}

bool vive_mkv_io_seekhead(uint64_t job)
{
    struct Sink *s = (struct Sink *)(uintptr_t)job;
    uint8_t bytes[128];
    uint64_t count;
    return vive_mkv_seekhead(bytes, sizeof(bytes), s->segment, s->info, s->tracks,
                            s->tags, s->cues, &count) && vive_mkv_io_position(job, s->seekhead) &&
           write_bytes(s, bytes, count);
}

int vive_mkv_sink_packet(AVFormatContext *out, AVPacket *packet)
{
    struct Sink *s = out->opaque;
    if (s->finished || s->claimed || (unsigned)packet->stream_index >= 2 || packet->pts == AV_NOPTS_VALUE ||
        packet->dts == AV_NOPTS_VALUE) {
        av_packet_unref(packet);
        return AVERROR(EINVAL);
    }
    struct Queue *q = &s->streams[packet->stream_index];
    struct Queued *n = av_mallocz(sizeof(*n));
    if (!n) { av_packet_unref(packet); return AVERROR(ENOMEM); }
    av_packet_move_ref(&n->packet, packet);
    if (q->tail) q->tail->next = n;
    else q->head = n;
    q->tail = n;

    return run_writer(s, false);
}

int vive_mkv_sink_trailer(AVFormatContext *out)
{
    struct Sink *s = out->opaque;
    return run_writer(s, true);
}

void vive_mkv_sink_close(AVFormatContext *out)
{
    struct Sink *s = out->opaque;
    if (!s) return;
    for (unsigned i = 0; i < 2; ++i) {
        struct Queued *n = s->streams[i].head;
        while (n) {
            struct Queued *next = n->next;
            vive_mkv_io_drop((uintptr_t)n);
            n = next;
        }
    }
    while (s->first_cue) {
        struct CueChunk *next = s->first_cue->next;
        av_free(s->first_cue);
        s->first_cue = next;
    }
    av_freep(&out->opaque);
}
