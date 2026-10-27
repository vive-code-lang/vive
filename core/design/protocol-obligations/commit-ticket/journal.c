#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern bool vive_drive_commit(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
extern int __real_fdatasync(int);

enum effect { acknowledged, written_unacknowledged, absent_unacknowledged };
struct run {
    const char *name;
    uint64_t site, serial, policy;
    enum effect effect;
    unsigned denials, misses;
    pthread_barrier_t *together;
    char path[64];
    unsigned prepares, issues, observations, aborts, delegated, sync_errors;
    bool ok;
    uint64_t returned_site, returned_serial, applied;
};
static _Thread_local struct run *active;

static void key(uint64_t site, uint64_t serial) {
    assert(active && active->site == site && active->serial == serial);
}

int __wrap_fdatasync(int fd) {
    if (active && active->effect == written_unacknowledged) {
        ++active->sync_errors;
        errno = EIO;
        return -1;
    }
    return __real_fdatasync(fd);
}

bool ct_begin(uint64_t site, uint64_t serial) {
    key(site, serial);
    return true;
}

bool ct_prepare(uint64_t site, uint64_t serial) {
    key(site, serial);
    return ++active->prepares > active->denials;
}

static uint64_t read_word(const char *path) {
    int fd = open(path, O_RDONLY);
    uint64_t value;
    assert(fd >= 0 && read(fd, &value, sizeof value) == sizeof value);
    assert(close(fd) == 0);
    return value;
}

bool ct_write(uint64_t site, uint64_t serial) {
    key(site, serial);
    ++active->issues;
    bool ack = false;
    if (active->effect != absent_unacknowledged) {
        uint64_t value = 123 + site;
        int fd = open(active->path, O_WRONLY);
        assert(fd >= 0 && pwrite(fd, &value, sizeof value, 0) == sizeof value);
        ack = fdatasync(fd) == 0;
        assert(ack || errno == EIO);
        assert(close(fd) == 0);
    }
    if (active->together) {
        int reached = pthread_barrier_wait(active->together);
        assert(reached == 0 || reached == PTHREAD_BARRIER_SERIAL_THREAD);
    }
    return ack;
}

bool ct_observe(uint64_t site, uint64_t serial, uint64_t *applied) {
    key(site, serial);
    if (++active->observations <= active->misses) return false;
    *applied = read_word(active->path) == 123 + site;
    return true;
}

bool ct_abort(uint64_t site, uint64_t serial) {
    key(site, serial);
    ++active->aborts;
    return true;
}

bool ct_delegate(uint64_t site, uint64_t serial) {
    key(site, serial);
    ++active->delegated;
    return true;
}

static void *drive(void *param) {
    struct run *r = param;
    active = r;
    strcpy(r->path, "/tmp/vive-commit-ticket-XXXXXX");
    int fd = mkstemp(r->path);
    uint64_t zero = 0;
    assert(fd >= 0 && write(fd, &zero, sizeof zero) == sizeof zero);
    assert(close(fd) == 0);
    r->returned_site = 51;
    r->returned_serial = 52;
    r->applied = 53;
    r->ok = vive_drive_commit(r->site, r->serial, r->policy,
                              &r->returned_site, &r->returned_serial, &r->applied);
    active = NULL;
    return NULL;
}

/* Reopen in a fresh process after the native call/threads finish. */
static uint64_t reopen(const struct run *r) {
    int fds[2];
    assert(pipe(fds) == 0);
    pid_t child = fork();
    assert(child >= 0);
    if (child == 0) {
        assert(close(fds[0]) == 0);
        uint64_t value = read_word(r->path);
        assert(write(fds[1], &value, sizeof value) == sizeof value);
        _exit(0);
    }
    assert(close(fds[1]) == 0);
    uint64_t value;
    assert(read(fds[0], &value, sizeof value) == sizeof value);
    assert(close(fds[0]) == 0);
    int status;
    assert(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 0);
    return value;
}

static void check(struct run *r, unsigned prepares, unsigned issues, unsigned observations,
                  unsigned aborts, unsigned delegated, bool ok, bool visible) {
    uint64_t word = reopen(r);
    assert(word == (visible ? 123 + r->site : 0));
    assert(r->prepares == prepares && r->issues == issues && r->observations == observations);
    assert(r->aborts == aborts && r->delegated == delegated && r->ok == ok);
    assert(r->sync_errors == (issues && r->effect == written_unacknowledged));
    assert(r->returned_site == (ok ? r->site : 51));
    assert(r->returned_serial == (ok ? r->serial : 52));
    assert(r->applied == (ok ? visible : 53));
    printf("%s site=%" PRIu64 " serial=%" PRIu64 " prepares=%u issues=%u observations=%u"
           " aborts=%u delegated=%u sync_eio=%u receipt=%u fresh=%" PRIu64 "\n",
           r->name, r->site, r->serial, prepares, issues, observations, aborts, delegated,
           r->sync_errors, ok, word);
    assert(unlink(r->path) == 0);
}

int main(void) {
    struct run refused = {.name="preflight-refused", .site=1, .serial=7, .denials=1};
    struct run retry = {.name="preflight-retried", .site=1, .serial=7, .policy=2, .denials=1};
    drive(&refused); check(&refused, 1, 0, 0, 1, 0, false, false);
    drive(&retry); check(&retry, 2, 1, 0, 0, 0, true, true);

    pthread_barrier_t both;
    assert(pthread_barrier_init(&both, NULL, 2) == 0);
    struct run written = {.name="lost-visible", .site=1, .serial=7, .effect=written_unacknowledged,
                          .misses=2, .together=&both};
    struct run absent = {.name="lost-absent", .site=2, .serial=7, .effect=absent_unacknowledged,
                         .misses=1, .together=&both};
    pthread_t a, b;
    assert(pthread_create(&a, NULL, drive, &written) == 0);
    assert(pthread_create(&b, NULL, drive, &absent) == 0);
    assert(pthread_join(a, NULL) == 0 && pthread_join(b, NULL) == 0);
    assert(pthread_barrier_destroy(&both) == 0);
    check(&written, 1, 1, 3, 0, 0, true, true);
    check(&absent, 1, 1, 2, 0, 0, true, false);

    struct run left = {.name="delegate-visible", .site=3, .serial=7, .effect=written_unacknowledged, .policy=1};
    struct run right = {.name="delegate-absent", .site=4, .serial=7, .effect=absent_unacknowledged, .policy=1};
    drive(&left); check(&left, 1, 1, 0, 0, 1, false, true);
    drive(&right); check(&right, 1, 1, 0, 0, 1, false, false);
}
