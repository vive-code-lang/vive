#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <spawn.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern bool vive_drive_commit(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
extern int __real_fdatasync(int);
extern char **environ;
static const char *self;

enum effect { acknowledged, written_unacknowledged, absent_unacknowledged };
struct run {
    const char *name;
    uint64_t site, serial, policy;
    enum effect effect;
    unsigned denials, misses;
    pthread_barrier_t *together;
    char path[64];
    unsigned prepares, issues, observations, aborts, delegated, sync_errors;
    bool probe_pending, probe_finished;
    unsigned refused_claims;
    char trace[32];
    bool ok;
    uint64_t returned_site, returned_serial, applied;
};
static _Thread_local struct run *active;
static struct run *stores[2];

static struct run *key(uint64_t site, uint64_t serial) {
    for (unsigned i = 0; i < 2; ++i) {
        struct run *r = stores[i];
        if (r && r->site == site && r->serial == serial) {
            assert(r == active);
            return r;
        }
    }
    abort();
}

static void event(struct run *r, char code) {
    size_t n = strlen(r->trace);
    assert(n + 1 < sizeof r->trace);
    r->trace[n] = code;
    r->trace[n + 1] = 0;
}

static void claim_path(const struct run *r, char path[128]) {
    int n = snprintf(path, 128, "%s.%" PRIu64 ".claim", r->path, r->serial);
    assert(n > 0 && n < 128);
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
    struct run *r = key(site, serial);
    char path[128];
    claim_path(r, path);
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (fd < 0) {
        assert(errno == EEXIST);
        ++r->refused_claims;
        event(r, 'b');
        return false;
    }
    assert(close(fd) == 0);
    event(r, 'B');
    return true;
}

bool ct_prepare(uint64_t site, uint64_t serial) {
    struct run *r = key(site, serial);
    bool ready = ++r->prepares > r->denials;
    event(r, ready ? 'P' : 'p');
    return ready;
}

static uint64_t read_word(const char *path) {
    int fd = open(path, O_RDONLY);
    uint64_t value;
    assert(fd >= 0 && read(fd, &value, sizeof value) == sizeof value);
    assert(close(fd) == 0);
    return value;
}

bool ct_write(uint64_t site, uint64_t serial) {
    struct run *r = key(site, serial);
    ++r->issues;
    bool ack = false;
    if (r->effect != absent_unacknowledged) {
        uint64_t value = 123 + site;
        int fd = open(r->path, O_WRONLY);
        assert(fd >= 0 && pwrite(fd, &value, sizeof value, 0) == sizeof value);
        ack = fdatasync(fd) == 0;
        assert(ack || errno == EIO);
        assert(close(fd) == 0);
    }
    event(r, ack ? 'W' : 'w');
    if (r->together) {
        int reached = pthread_barrier_wait(r->together);
        assert(reached == 0 || reached == PTHREAD_BARRIER_SERIAL_THREAD);
    }
    return ack;
}

/* The newly exec'd process receives only a path and key, not our memory. */
static void probe_key(const struct run *r, uint64_t request, const char *mode, const char *where) {
    char site[24], serial[24];
    snprintf(site, sizeof site, "%" PRIu64, r->site);
    snprintf(serial, sizeof serial, "%" PRIu64, request);
    char *args[] = {(char *)self, (char *)mode, (char *)r->path, site, serial, (char *)where, NULL};
    pid_t child;
    assert(posix_spawn(&child, self, NULL, NULL, args, environ) == 0);
    int status;
    assert(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

bool ct_observe(uint64_t site, uint64_t serial, uint64_t *applied) {
    struct run *r = key(site, serial);
    if (++r->observations <= r->misses) {
        event(r, 'o');
        if (r->probe_pending && r->observations == 1) probe_key(r, r->serial, "duplicate", "pending");
        return false;
    }
    *applied = read_word(r->path) == 123 + site;
    event(r, 'O');
    return true;
}

bool ct_abort(uint64_t site, uint64_t serial) {
    struct run *r = key(site, serial);
    ++r->aborts;
    event(r, 'A');
    return true;
}

bool ct_delegate(uint64_t site, uint64_t serial) {
    struct run *r = key(site, serial);
    ++r->delegated;
    event(r, 'D');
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
    if (r->probe_finished) probe_key(r, r->serial, "duplicate", "after-return");
    if (r->probe_pending) probe_key(r, r->serial + 1, "fresh-key", "same-site");
    printf("%s site=%" PRIu64 " serial=%" PRIu64 " prepares=%u issues=%u observations=%u"
           " aborts=%u delegated=%u sync_eio=%u receipt=%u output=%" PRIu64
           " fresh=%" PRIu64 " trace=%s\n", r->name, r->site, r->serial, r->prepares,
           r->issues, r->observations, r->aborts, r->delegated, r->sync_errors, r->ok,
           r->applied, word, r->trace);
    char claim[128];
    claim_path(r, claim);
    assert(unlink(claim) == 0);
    assert(unlink(r->path) == 0);
}

int main(int argc, char **argv) {
    self = argv[0];
    if (argc == 6) {
        bool fresh = !strcmp(argv[1], "fresh-key");
        bool observe_claim = !strcmp(argv[1], "observe-claim");
        assert(fresh || observe_claim || !strcmp(argv[1], "duplicate"));
        struct run dup = {.site=strtoull(argv[3], NULL, 10), .serial=strtoull(argv[4], NULL, 10)};
        assert(strlen(argv[2]) < sizeof dup.path);
        strcpy(dup.path, argv[2]);
        stores[0] = active = &dup;
        dup.denials = fresh;
        uint64_t site = 51, serial = 52, applied = 53;
        bool ok = vive_drive_commit(dup.site, dup.serial, 0, &site, &serial, &applied);
        if (observe_claim) {
            printf("claim-probe ok=%u issues=%u output=%" PRIu64 " fresh=%" PRIu64 " trace=%s\n",
                   ok, dup.issues, applied, reopen(&dup), dup.trace);
            return 0;
        }
        assert(!ok && !dup.issues);
        if (fresh) {
            assert(!dup.refused_claims && dup.prepares == 1 && dup.aborts == 1 && !strcmp(dup.trace, "BpA"));
            char claim[128];
            claim_path(&dup, claim);
            assert(unlink(claim) == 0);
        } else {
            assert(dup.refused_claims == 1 && !dup.prepares && !strcmp(dup.trace, "b"));
        }
        assert(site == 51 && serial == 52 && applied == 53);
        printf("%s-%s site=%" PRIu64 " serial=%" PRIu64 " trace=%s\n",
               argv[1], argv[5], dup.site, dup.serial, dup.trace);
        return 0;
    }
    assert(argc == 1);
    struct run refused = {.name="preflight-refused", .site=1, .serial=7, .denials=1};
    struct run retry = {.name="preflight-retried", .site=1, .serial=7, .policy=2, .denials=1};
    stores[0] = &refused;
    drive(&refused); check(&refused, 1, 0, 0, 1, 0, false, false);
    stores[0] = &retry;
    drive(&retry); check(&retry, 2, 1, 0, 0, 0, true, true);

    pthread_barrier_t both;
    assert(pthread_barrier_init(&both, NULL, 2) == 0);
    struct run written = {.name="lost-visible", .site=1, .serial=7, .effect=written_unacknowledged,
                          .misses=2, .together=&both, .probe_pending=true, .probe_finished=true};
    struct run absent = {.name="lost-absent", .site=2, .serial=7, .effect=absent_unacknowledged,
                         .misses=1, .together=&both};
    pthread_t a, b;
    stores[0] = &written; stores[1] = &absent;
    assert(pthread_create(&a, NULL, drive, &written) == 0);
    assert(pthread_create(&b, NULL, drive, &absent) == 0);
    assert(pthread_join(a, NULL) == 0 && pthread_join(b, NULL) == 0);
    assert(pthread_barrier_destroy(&both) == 0);
    check(&written, 1, 1, 3, 0, 0, true, true);
    check(&absent, 1, 1, 2, 0, 0, true, false);

    struct run left = {.name="delegate-visible", .site=3, .serial=7, .effect=written_unacknowledged,
                       .policy=1, .probe_finished=true};
    struct run right = {.name="delegate-absent", .site=4, .serial=7, .effect=absent_unacknowledged, .policy=1};
    stores[0] = &left; stores[1] = &right;
    drive(&left); check(&left, 1, 1, 0, 0, 1, false, true);
    drive(&right); check(&right, 1, 1, 0, 0, 1, false, false);
}
