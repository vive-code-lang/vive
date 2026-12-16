#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include "channel.h"

extern bool vive_route(uint64_t, uint64_t, uint64_t *, uint64_t *);
enum mode { direct, forward, stale, retired, denied, relabel };
static enum mode route;
struct job {
    uint64_t id, request, result_id, result_request, physical[2];
    unsigned offers, permits, redirects, forwarded, attempts, allocations, frees;
    bool deny, admitted, pending, done;
    void *allocation;
    pthread_t thread;
};
static struct job jobs[2];
static _Thread_local struct job *self;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;

static uint64_t frame(uint64_t id, uint64_t request) { return 256 * id + request; }

void *da_alloc(size_t size) {
    assert(self && !self->allocation && size == sizeof(uint64_t));
    ++self->attempts;
    if (self->deny) return NULL;
    self->allocation = malloc(size);
    assert(self->allocation);
    ++self->allocations;
    return self->allocation;
}

void da_free(void *p) {
    assert(p && self->allocation == p);
    pthread_mutex_lock(&lock);
    self->pending = false;
    pthread_mutex_unlock(&lock);
    ++self->frees;
    self->allocation = NULL;
    free(p);
}

bool da_announce(uint64_t id, uint64_t request) {
    assert(self->id == id && self->request == request && self->allocation);
    pthread_mutex_lock(&lock);
    self->admitted = true;
    self->pending = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return true;
}

bool da_receive(uint64_t id, uint64_t request, uint64_t *seen, uint64_t *reply) {
    assert(id == self->id && request == self->request && self->allocation);
    pthread_mutex_lock(&lock);
    while (!self->permits) pthread_cond_wait(&changed, &lock);
    --self->permits;
    pthread_mutex_unlock(&lock);
    uint64_t wire;
    assert(vv_rt_channel_recv(false, &wire) && self->offers < 2);
    self->physical[self->offers++] = wire;
    *seen = route == relabel ? id : wire / 256;
    *reply = route == relabel ? request : wire % 256;
    return true;
}

bool da_redirect(uint64_t id, uint64_t request, uint64_t seen, uint64_t reply) {
    assert(id == self->id && request == self->request && self->allocation && !self->frees);
    assert(id != seen || request != reply);
    uint64_t wire = frame(seen, reply);
    assert(wire == self->physical[self->offers - 1]);
    pthread_mutex_lock(&lock);
    for (unsigned i = 0; i < 2; ++i) {
        if (jobs[i].pending && jobs[i].id == seen && jobs[i].request == reply) {
            assert(vv_rt_channel_send(false, wire));
            ++self->forwarded;
            break;
        }
    }
    ++self->redirects;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return true;
}

static void *worker(void *arg) {
    self = arg;
    self->result_id = 51;
    self->result_request = 52;
    bool ok = vive_route(self->id, self->request, &self->result_id, &self->result_request);
    assert(ok == !self->deny && self->attempts == 1 && !self->allocation);
    if (ok) {
        assert(self->result_id == self->id && self->result_request == self->request);
        assert(self->allocations == 1 && self->frees == 1);
    } else {
        assert(self->result_id == 51 && self->result_request == 52);
        assert(!self->admitted && !self->allocations && !self->frees);
    }
    pthread_mutex_lock(&lock);
    self->done = true;
    pthread_cond_broadcast(&changed);
    pthread_mutex_unlock(&lock);
    return NULL;
}

/* These gates choose a particular interleaving. The original FIFO carries each word. */
static void turn(struct job *j, bool settles) {
    pthread_mutex_lock(&lock);
    unsigned before = j->redirects;
    ++j->permits;
    pthread_cond_broadcast(&changed);
    while (!j->done && j->redirects == before) pthread_cond_wait(&changed, &lock);
    assert(j->done == settles);
    pthread_mutex_unlock(&lock);
}

int main(int argc, char **argv) {
    assert(argc == 3);
    const char *modes[] = {"direct", "forward", "stale", "retired", "denied", "relabel"};
    for (route = direct; route <= relabel && strcmp(modes[route], argv[1]); ++route) {}
    assert(route <= relabel);
    unsigned reverse = (unsigned)atoi(argv[2]);
    assert(reverse < 2);
    struct job *a = &jobs[reverse], *b = &jobs[1 - reverse];
    jobs[0].id = 7; jobs[1].id = 23;
    jobs[0].request = jobs[1].request = 19;
    b->deny = route == denied;
    vv_rt_channel_init(true, true);
    for (unsigned i = 0; i < 2; ++i) {
        struct job *j = i ? b : a;
        assert(pthread_create(&j->thread, NULL, worker, j) == 0);
        pthread_mutex_lock(&lock);
        while (!j->admitted && !j->done) pthread_cond_wait(&changed, &lock);
        pthread_mutex_unlock(&lock);
    }
    assert(a->allocation && (b->allocation != NULL) == !b->deny && a->allocation != b->allocation);
    if (route == stale) {
        assert(vv_rt_channel_send(false, frame(a->id,18)));
        turn(a, false);
    }
    assert(vv_rt_channel_send(false, frame(a->id,19)));
    if (route == forward || route == relabel) turn(b, route == relabel);
    if (route != relabel) turn(a, true);
    if (route == retired) {
        assert(vv_rt_channel_send(false, frame(a->id,19)));
        turn(b, false);
    }
    if (!b->deny) {
        assert(vv_rt_channel_send(false, frame(b->id,19)));
        turn(route == relabel ? a : b, true);
    }
    assert(pthread_join(a->thread, NULL) == 0 && pthread_join(b->thread, NULL) == 0);
    assert(a->offers == 1u + (route == stale));
    assert(b->offers == (unsigned)!b->deny + (route == forward || route == retired));
    assert(a->physical[a->offers - 1] == frame(route == relabel ? b->id : a->id,19));
    uint64_t last_b = b->offers ? b->physical[b->offers - 1] : 0;
    if (!b->deny) assert(last_b == frame(route == relabel ? a->id : b->id,19));
    assert(a->redirects == (route == stale) && b->redirects == (route == forward || route == retired));
    assert(!a->forwarded && b->forwarded == (route == forward));
    if (route == stale) assert(a->physical[0] == frame(a->id,18));
    if (route == forward || route == retired) assert(b->physical[0] == frame(a->id,19));
    vv_rt_channel_close(true);
    uint64_t extra;
    assert(!vv_rt_channel_recv(false, &extra) && vv_rt_channel_peer_closed());
    printf("%s first=%" PRIu64 " second=%" PRIu64 " redirects=%u,%u offers=%u,%u"
           " final_wire=%" PRIu64 ",%" PRIu64 " receipts=1,%u output_ids=%" PRIu64 ",%" PRIu64
           " request=19 attempts=%u allocations=%u frees=%u\n", modes[route], a->id, b->id, a->redirects, b->redirects,
           a->offers, b->offers, a->physical[a->offers - 1]/256, last_b/256,
           !b->deny, a->result_id, b->result_id, a->attempts + b->attempts,
           a->allocations + b->allocations, a->frees + b->frees);
}
