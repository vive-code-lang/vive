/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "parallel.h"

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <libavutil/frame.h>
#include <libavutil/error.h>
#include "../encode/native.h"

bool vive_parallel_decode(uint64_t job, uint64_t limit, uint64_t *offered);
bool vive_parallel_encode(uint64_t job, uint64_t *accepted, uint64_t *written);
bool ve_frame_new(uint64_t *out);
bool ve_frame_unref(uint64_t handle);
bool ve_frame_free(uint64_t handle);
bool ve_packet_new(uint64_t *out);
bool ve_packet_unref(uint64_t handle);
bool ve_packet_free(uint64_t handle);
#ifdef VIVE_TRANSCODE_TESTS
void vt_start_test_probes(void);
#endif

enum Role { no_role, decoder_role, encoder_role };
enum Payload { empty_cell, video_frame, audio_packet };
struct Pipeline {
    struct VPCommand command;
    pthread_mutex_t lock;
    pthread_cond_t changed;
    AVFrame *cell;
    AVPacket *audio;
    AVFormatContext *audio_output;
    enum Payload payload;
    int audio_index;
    AVRational audio_time_base;
    uint64_t limit, produced, consumed, offered;
    uint64_t source, stream;
    bool ready, enc_claimed, started, tx_done, tx_ok, rx_done, cancelled;
    bool decode_ok, worker_left, hflip;
    int cancel_fd[2];
#ifdef VIVE_ENCODE_TESTS
    atomic_uint fault_ordinal;
#endif
#ifdef VIVE_RECODE_TESTS
    bool trace, hold_consumer, cancel_full, saw_full;
#endif
};
static _Thread_local struct Pipeline *active;
static _Thread_local enum Role role;

static struct Pipeline *claim(uint64_t selector, enum Role required)
{
    return !selector && role == required ? active : NULL;
}

#ifdef VIVE_RECODE_TESTS
static void worker_event(const struct Pipeline *q, const char *event,
                         enum Role who, pthread_t tid, bool ok)
{
    if (q->trace)
        fprintf(stderr, "VIVE_PARALLEL worker %s %s %" PRIuPTR " %d\n",
                event, who == decoder_role ? "decode" : "encode", (uintptr_t)tid, ok);
}

static void queue_event(const struct Pipeline *q, const char *event,
                        uint64_t index, const AVFrame *frame)
{
    if (q->trace)
        fprintf(stderr, "VIVE_PARALLEL queue %s %" PRIu64 " %p %" PRId64 "\n",
                event, index, (void *)frame, frame ? frame->best_effort_timestamp : AV_NOPTS_VALUE);
}

static void audio_event(const struct Pipeline *q, const char *event, const AVPacket *p)
{
    if (q->trace)
        fprintf(stderr, "VIVE_PARALLEL audio %s %p %" PRId64 " %d\n",
                event, (void *)p->data, p->pts, p->size);
}

void vp_trace_mux(const AVPacket *p)
{
    if (active && active->audio && active->trace)
        fprintf(stderr, "VIVE_AV_MUX %d %" PRId64 " %" PRId64 " %" PRId64 " %d %p\n",
                p->stream_index, p->pts, p->dts, p->duration, p->size, (void *)p->data);
}
#else
#define worker_event(...) ((void)0)
#define queue_event(...) ((void)0)
#define audio_event(...) ((void)0)
#endif

#ifdef VIVE_ENCODE_TESTS
/* A diagnostic fault ordinal belongs to the job, even when both stages
   allocate or free shells. Ordinary serial commands retain their own count. */
unsigned vp_fault_ordinal(unsigned *serial_count)
{
    return active ? atomic_fetch_add_explicit(&active->fault_ordinal, 1, memory_order_relaxed) + 1
                  : ++*serial_count;
}
#endif

int vp_cancel_fd(void)
{
    return active && role == decoder_role ? active->cancel_fd[0] : -1;
}

bool vp_dec_alive(uint64_t job)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool alive = !q->cancelled;
    pthread_mutex_unlock(&q->lock);
    return alive;
}

/* The producer keeps its RecodeInput and Decoder. While parked, the consumer
   borrows exactly this input to initialize its encoder and admit its output. */
bool vp_dec_ready(uint64_t job, uint64_t input, uint64_t stream)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool ok = !q->ready && !q->cancelled;
    if (ok) {
        q->source = input;
        q->stream = stream;
        q->ready = true;
        pthread_cond_broadcast(&q->changed);
        while (!q->started && !q->cancelled)
            pthread_cond_wait(&q->changed, &q->lock);
        ok = q->started && !q->cancelled;
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

bool vp_enc_source(uint64_t job, uint64_t *input, uint64_t *stream)
{
    struct Pipeline *q = claim(job, encoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    while (!q->ready && !q->tx_done && !q->cancelled)
        pthread_cond_wait(&q->changed, &q->lock);
    bool ok = q->ready && !q->enc_claimed && !q->cancelled;
    if (ok) {
        q->enc_claimed = true;
        *input = q->source;
        *stream = q->stream;
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

bool vp_enc_start(uint64_t job)
{
    struct Pipeline *q = claim(job, encoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool ok = q->enc_claimed && !q->started && !q->cancelled;
    if (ok) {
        q->source = 0;
        q->started = true;
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

static int copy_duration(AVDictionary **dst, const AVDictionary *src)
{
    const AVDictionaryEntry *tag = av_dict_get(src, "DURATION", NULL, 0);
    return tag ? av_dict_set(dst, tag->key, tag->value, AV_DICT_DONT_OVERWRITE) : 0;
}

/* The consumer still holds the producer at the header rendezvous. Copy the
   selected description before either thread resumes using the input. */
int vp_add_audio_stream(AVFormatContext *output)
{
    struct Pipeline *q = active;
    if (!q || !q->audio) return 0;
    if (role != encoder_role || !q->source || q->audio_output) return AVERROR(EINVAL);
    AVFormatContext *input = (AVFormatContext *)(uintptr_t)q->source;
    for (unsigned i = 0; i < input->nb_streams; ++i) {
        const AVStream *in = input->streams[i];
        const AVCodecParameters *p = in->codecpar;
        if (p->codec_type != AVMEDIA_TYPE_AUDIO) continue;
        if (p->codec_id != AV_CODEC_ID_PCM_S16LE || p->sample_rate != 48000 ||
            p->ch_layout.nb_channels != 1) return AVERROR_INVALIDDATA;
        AVStream *out = avformat_new_stream(output, NULL);
        if (!out) return AVERROR(ENOMEM);
        out->time_base = in->time_base;
        q->audio_index = (int)i;
        q->audio_time_base = in->time_base;
        int rc = avcodec_parameters_copy(out->codecpar, p);
        /* A nonseekable Matroska header can use the input's duration hints
           before either stream drains. Only mapped tracks contribute. */
        if (rc >= 0) rc = copy_duration(&output->metadata, input->metadata);
        if (rc >= 0) rc = copy_duration(&output->streams[0]->metadata, input->streams[q->stream]->metadata);
        if (rc >= 0) rc = copy_duration(&out->metadata, in->metadata);
        if (rc >= 0) q->audio_output = output;
        return rc;
    }
    return AVERROR_STREAM_NOT_FOUND;
}

bool vp_is_audio(uint64_t job, uint64_t stream, uint64_t *selected)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q) return false;
    *selected = q->audio && stream == (uint64_t)q->audio_index;
    return true;
}

static bool wait_for_space(struct Pipeline *q, const AVFrame *frame)
{
    if (q->payload != empty_cell && !q->cancelled) {
        queue_event(q, "full", q->produced, frame);
#ifdef VIVE_RECODE_TESTS
        q->saw_full = true;
        pthread_cond_broadcast(&q->changed);
#endif
    }
    while (q->payload != empty_cell && !q->cancelled)
        pthread_cond_wait(&q->changed, &q->lock);
    return !q->cancelled && !q->tx_done && q->started;
}

bool vp_offer(uint64_t job, uint64_t picture, uint64_t *empty)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q) return false;
    AVFrame *frame = (AVFrame *)(uintptr_t)picture;
    pthread_mutex_lock(&q->lock);
    bool ok = wait_for_space(q, frame);
    if (ok) {
        *empty = (uintptr_t)q->cell;
        q->cell = frame;
        q->payload = video_frame;
        queue_event(q, "put", q->produced, frame);
        ++q->produced;
        pthread_cond_broadcast(&q->changed);
    } else {
        queue_event(q, "refused", q->produced, frame);
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

bool vp_offer_audio(uint64_t job, uint64_t packet)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q || !q->audio) return false;
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    if (p->stream_index != q->audio_index) return false;
    pthread_mutex_lock(&q->lock);
    bool ok = wait_for_space(q, NULL);
    if (ok) {
        av_packet_move_ref(q->audio, p);
        q->audio->time_base = q->audio_time_base;
        q->payload = audio_packet;
        audio_event(q, "put", q->audio);
        pthread_cond_broadcast(&q->changed);
    } else {
        audio_event(q, "refused", p);
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

/* A single byte makes cancellation sticky for a decoder waiting on an open
   pipe. No timing deadline or flag change is imposed on the user's input. */
static void cancel_locked(struct Pipeline *q)
{
    if (!q->cancelled) {
        q->cancelled = true;
        queue_event(q, "cancel", q->consumed, NULL);
        char cancel = 1;
        ssize_t n;
        do { n = write(q->cancel_fd[1], &cancel, 1); } while (n < 0 && errno == EINTR);
    }
    pthread_cond_broadcast(&q->changed);
}

bool vp_take(uint64_t job, uint64_t empty, uint64_t *picture, uint64_t *why)
{
    struct Pipeline *q = claim(job, encoder_role);
    if (!q) { *why = 3; return false; }
    pthread_mutex_lock(&q->lock);
#ifdef VIVE_RECODE_TESTS
    if (q->hold_consumer || q->cancel_full) {
        while (!q->saw_full && !q->tx_done && !q->cancelled)
            pthread_cond_wait(&q->changed, &q->lock);
        if (q->cancel_full && q->saw_full) cancel_locked(q);
        q->hold_consumer = q->cancel_full = false;
    }
#endif
    while (q->payload == empty_cell && !q->tx_done && !q->cancelled)
        pthread_cond_wait(&q->changed, &q->lock);
    bool ok = q->payload == video_frame && !q->cancelled;
    if (ok) {
        queue_event(q, "get", q->consumed, q->cell);
        *picture = (uintptr_t)q->cell;
        q->cell = (AVFrame *)(uintptr_t)empty;
        q->payload = empty_cell;
        ++q->consumed;
        pthread_cond_broadcast(&q->changed);
    } else {
        *why = q->cancelled ? 3 : q->payload == audio_packet ? 4 : q->tx_ok ? 0 : 2;
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

bool vp_take_audio(uint64_t job, uint64_t writer, uint64_t empty)
{
    struct Pipeline *q = claim(job, encoder_role);
    if (!q || (uintptr_t)q->audio_output != writer) return false;
    pthread_mutex_lock(&q->lock);
    bool ok = q->payload == audio_packet && !q->cancelled;
    if (ok) {
        audio_event(q, "get", q->audio);
        av_packet_move_ref((AVPacket *)(uintptr_t)empty, q->audio);
        q->payload = empty_cell;
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return ok;
}

bool vp_dec_done(uint64_t job, uint64_t success)
{
    struct Pipeline *q = claim(job, decoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool fresh = !q->tx_done;
    if (fresh) {
        q->tx_done = true;
        q->tx_ok = success != 0;
        queue_event(q, "end", q->produced, NULL);
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    return fresh;
}

bool vp_enc_done(uint64_t job, uint64_t success)
{
    struct Pipeline *q = claim(job, encoder_role);
    if (!q) return false;
    pthread_mutex_lock(&q->lock);
    bool fresh = !q->rx_done;
    AVFrame *discard = NULL;
    AVPacket *discard_audio = NULL;
    if (fresh) {
        q->rx_done = true;
        if (!success || !q->tx_done) cancel_locked(q);
        if (q->payload == video_frame) {
            discard = q->cell;
            queue_event(q, "drop", q->consumed, discard);
        } else if (q->payload == audio_packet) {
            discard_audio = q->audio;
            audio_event(q, "drop", discard_audio);
        }
        q->payload = empty_cell;
        pthread_cond_broadcast(&q->changed);
    }
    pthread_mutex_unlock(&q->lock);
    /* Once cancelled the producer cannot swap this shell again. */
    return fresh && (!discard || ve_frame_unref((uintptr_t)discard)) &&
           (!discard_audio || ve_packet_unref((uintptr_t)discard_audio));
}

static void *decode_worker(void *arg)
{
    struct Pipeline *q = arg;
    active = q;
    role = decoder_role;
    vp_bind_decoder_command(&q->command);
#ifdef VIVE_TRANSCODE_TESTS
    vt_start_test_probes();
#endif
    worker_event(q, "start", role, pthread_self(), true);
    q->decode_ok = vive_parallel_decode(0, q->limit, &q->offered);
    /* Also wake an endpoint when the checked export exits before enrollment,
       e.g. an allocation refusal. Its scalar outputs remain unpublished. */
    vp_dec_done(0, false);
    worker_event(q, "finish", role, pthread_self(), q->decode_ok);
    vp_unbind_decoder_command();
    role = no_role;
    active = NULL;
    pthread_mutex_lock(&q->lock);
    q->worker_left = true;
    pthread_cond_broadcast(&q->changed);
    pthread_mutex_unlock(&q->lock);
    return NULL;
}

bool vp_hflip_enabled(void)
{
    return active && role == encoder_role && active->hflip;
}

static bool run_job(uint64_t limit, uint64_t *accepted, uint64_t *written, bool hflip, bool audio)
{
    struct Pipeline q = {.lock=PTHREAD_MUTEX_INITIALIZER, .changed=PTHREAD_COND_INITIALIZER, .limit=limit, .hflip=hflip};
    bool ok = false;
    uint64_t cell, frames, packets;
    pthread_t child;
    if (active || pipe(q.cancel_fd) < 0) return false;
    if (fcntl(q.cancel_fd[0], F_SETFD, FD_CLOEXEC) < 0 ||
        fcntl(q.cancel_fd[1], F_SETFD, FD_CLOEXEC) < 0) goto close_pipe;
    active = &q;
    role = encoder_role;
    if (!ve_frame_new(&cell)) goto close_pipe;
    q.cell = (AVFrame *)(uintptr_t)cell;
    if (audio) {
        if (!ve_packet_new(&cell)) goto release_cell;
        q.audio = (AVPacket *)(uintptr_t)cell;
    }
    vp_capture_command(&q.command);
#ifdef VIVE_RECODE_TESTS
    q.trace = getenv("VIVE_PARALLEL_TRACE") != NULL;
    q.hold_consumer = getenv("VIVE_PARALLEL_HOLD_CONSUMER") != NULL;
    q.cancel_full = getenv("VIVE_PARALLEL_CANCEL_FULL") != NULL;
#endif
    int rc = pthread_create(&child, NULL, decode_worker, &q);
    if (rc) {
        ve_recode_error("launch decoder worker", AVERROR(rc));
        goto release_cell;
    }
    worker_event(&q, "start", role, pthread_self(), true);
    ok = vive_parallel_encode(0, &frames, &packets);
    vp_enc_done(0, false);
    worker_event(&q, "finish", role, pthread_self(), ok);
    rc = pthread_join(child, NULL);
    if (rc) {
        /* No resource can be freed until the decoder's final use of q. */
        pthread_mutex_lock(&q.lock);
        while (!q.worker_left) pthread_cond_wait(&q.changed, &q.lock);
        pthread_mutex_unlock(&q.lock);
        pthread_detach(child);
        ve_recode_error("join decoder worker", AVERROR(rc));
        ok = false;
    } else {
        worker_event(&q, "join", decoder_role, child, q.decode_ok);
    }
    ok = ok && q.decode_ok && q.tx_ok && !q.cancelled &&
         frames == q.offered && frames == q.produced && frames == q.consumed;
release_cell:
    if (q.audio && !ve_packet_free((uintptr_t)q.audio)) ok = false;
    if (!ve_frame_free((uintptr_t)q.cell)) ok = false;
close_pipe:
    role = no_role;
    active = NULL;
    close(q.cancel_fd[0]);
    close(q.cancel_fd[1]);
    pthread_cond_destroy(&q.changed);
    pthread_mutex_destroy(&q.lock);
    if (ok) { *accepted = frames; *written = packets; }
    return ok;
}

bool vp_job(uint64_t limit, uint64_t *accepted, uint64_t *written)
{
    return run_job(limit, accepted, written, false, false);
}

bool vp_hflip_job(uint64_t limit, uint64_t *accepted, uint64_t *written)
{
    return run_job(limit, accepted, written, true, false);
}

bool vp_audio_job(uint64_t limit, uint64_t *accepted, uint64_t *written)
{
    return run_job(limit, accepted, written, false, true);
}
