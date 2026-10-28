/* One read into the submitted allocation. Cancellation acknowledgment has its own pipe. */
#include "provider.h"
#include <errno.h>
#include <poll.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>

enum feed_kind { bytes_feed, io_failure };
struct read_plan {
    enum feed_kind kind;
    size_t bytes;
    uint64_t payload;
    int deny_publish, first_pending, stale_wire;
};
struct worker {
    uint64_t id, generation;
    vv_buffer backing;
    struct read_plan plan;
    int input[2], completion[2], ack[2], gate[2];
    int cancelled, acknowledged, joined, polled, injected;
    pthread_t thread;
    ssize_t count;
    int error;
    void *read_address;
    pid_t tid;
    uint64_t read_started, read_completed;
};
static struct worker registry[2];
static struct read_plan plans[2];
struct transfer {
    uintptr_t original, kernel, returned;
    ssize_t read_count;
    int read_error;
    pid_t tid;
    uint64_t read_started, read_completed, joined, published;
};
static struct transfer physical[2];
static uint64_t serial;
static unsigned issued, joins, releases, open_fds, pending_polls, stale_notices;
static unsigned targets_while_other_live;
static unsigned ack_while_owned, ack_after_return;

static void require_io(int ok) { if (!ok) abort(); }

static uint64_t event_time(void) {
    struct timespec time;
    require_io(clock_gettime(CLOCK_MONOTONIC,&time)==0);
    return (uint64_t)time.tv_sec*UINT64_C(1000000000)+(uint64_t)time.tv_nsec;
}

static void close_fd(int *fd) {
    if (*fd >= 0) {
        require_io(close(*fd) == 0);
        *fd = -1;
        --open_fds;
    }
}
static int open_pair(int pair[2]) {
    if (pipe(pair) < 0) return 0;
    open_fds += 2;
    return 1;
}
static void dispose(struct worker *j) {
    int *pairs[] = {j->input,j->completion,j->ack,j->gate};
    for (size_t i=0; i<4; ++i) { close_fd(pairs[i]); close_fd(pairs[i]+1); }
    j->id = 0;
}
static void signal_word(int fd, uint64_t tag) {
    require_io(write(fd,&tag,sizeof(tag)) == (ssize_t)sizeof(tag));
}
static uint64_t receive_word(int fd) {
    uint64_t tag;
    require_io(read(fd,&tag,sizeof(tag)) == (ssize_t)sizeof(tag));
    return tag;
}
static struct worker *lookup(uint64_t id) {
    for (size_t i=0;i<2;++i)
        if (id && registry[i].id == id) return &registry[i];
    return NULL;
}
static void *worker_read(void *arg) {
    struct worker *j=arg;
    receive_word(j->gate[0]);
    int fd = j->plan.kind == io_failure ? j->input[1] : j->input[0];
    j->tid = gettid();
    j->read_address = j->backing.data;
    j->read_started=event_time();
    j->count = read(fd, j->read_address, sizeof(uint64_t));
    j->error = j->count < 0 ? errno : 0;
    j->read_completed=event_time();
    signal_word(j->completion[1], j->generation);
    return NULL;
}
bool vive_provider_publish(vv_buffer data, uint64_t generation, uint64_t *out) {
    struct worker *j=NULL;
    for (size_t i=0;i<2;++i) if (!registry[i].id) { j=&registry[i]; break; }
    if (!j || serial==UINT64_MAX || !data.len || !data.data) return false;
    *j = (struct worker){.generation=generation,.backing=data,.plan=plans[j-registry],
        .input={-1,-1},.completion={-1,-1},.ack={-1,-1},.gate={-1,-1}};
    if (!open_pair(j->input) || !open_pair(j->completion) || !open_pair(j->ack) ||
        !open_pair(j->gate) || j->plan.deny_publish ||
        pthread_create(&j->thread,NULL,worker_read,j) != 0) {
        dispose(j);
        j->backing = (vv_buffer){0};
        return false;
    }
    physical[j-registry].original=(uintptr_t)data.data;
    j->id=++serial;
    *out=j->id;
    ++issued;
    return true;
}
bool vive_provider_cancel(uint64_t id) {
    struct worker *j=lookup(id);
    if (!j || j->cancelled || j->joined) return false;
    signal_word(j->ack[1],j->generation);
    j->cancelled=1;
    return true;
}
bool vive_provider_ack(uint64_t id) {
    struct worker *j=lookup(id);
    if (!j || !j->cancelled || j->acknowledged) return false;
    if (receive_word(j->ack[0]) != j->generation) return false;
    j->acknowledged=1;
    if (j->joined) ++ack_after_return; else ++ack_while_owned;
    if (j->joined) dispose(j);
    return true;
}
bool vive_provider_target(uint64_t id, vv_buffer *data, uint64_t *bytes, uint64_t *io_error) {
    struct worker *j=lookup(id);
    if (!j || j->joined) return false;
    if (j->plan.first_pending && !j->polled) {
        struct pollfd pollfd={.fd=j->completion[0],.events=POLLIN};
        require_io(poll(&pollfd,1,0)==0);
        j->polled=1;
        ++pending_polls;
        return false;
    }
    if (j->plan.stale_wire && !j->injected) {
        signal_word(j->completion[1],j->generation ^ 1);
        require_io(receive_word(j->completion[0]) != j->generation);
        j->injected=1;
        ++stale_notices;
        return false;
    }
    if (j->plan.kind == bytes_feed) {
        if (j->plan.bytes)
            require_io(write(j->input[1], &j->plan.payload, j->plan.bytes)==(ssize_t)j->plan.bytes);
        close_fd(&j->input[1]);
    }
    signal_word(j->gate[1],j->generation);
    require_io(receive_word(j->completion[0]) == j->generation);
    require_io(pthread_join(j->thread,NULL)==0);
    ++joins;
    physical[j-registry].joined=event_time();
    j->joined=1;
    physical[j-registry].kernel=(uintptr_t)j->read_address;
    physical[j-registry].read_count=j->count;
    physical[j-registry].read_error=j->error;
    physical[j-registry].tid=j->tid;
    physical[j-registry].read_started=j->read_started;
    physical[j-registry].read_completed=j->read_completed;
    const struct worker *other = j==registry ? registry+1 : registry;
    if (other->id && other->acknowledged && !other->joined && other->backing.data)
        ++targets_while_other_live;
    *bytes=j->count<0 ? 0 : (uint64_t)j->count;
    *io_error=(uint64_t)j->error;
    *data=j->backing;
    j->backing=(vv_buffer){0};
    physical[j-registry].returned=(uintptr_t)data->data;
    physical[j-registry].published=event_time();
    ++releases;
    if (!j->cancelled || j->acknowledged) dispose(j);
    return true;
}
