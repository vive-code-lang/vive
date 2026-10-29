#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <unistd.h>

/* Refusal injection happens before acquisition or after successful physical
   settlement. It does not simulate retrying an OS close that failed. */
static unsigned descriptors, closed, close_order, opens, releases;
static int issued[4];
static unsigned owner[4];
static unsigned fail_open, fail_release, behavior;
static char events[4096];
static size_t event_length;

void ec_require(bool condition) { if (!condition) abort(); }
static void event(const char *format, ...) {
    if (event_length) events[event_length++] = ',';
    va_list args;
    va_start(args, format);
    int count = vsnprintf(events + event_length, sizeof events - event_length, format, args);
    va_end(args);
    ec_require(count > 0 && (size_t)count < sizeof events - event_length);
    event_length += (size_t)count;
}
void ec_reset(void) {
    ec_require(descriptors == closed);
    descriptors = closed = close_order = opens = releases = 0;
    event_length = 0;
    events[0] = 0;
}
void sc_configure(unsigned open_ordinal, unsigned release_mask, unsigned variant) {
    fail_open = open_ordinal; fail_release = release_mask; behavior = variant;
}
unsigned ec_acquired(void) { return descriptors; }
unsigned ec_closed(void) { return closed; }
unsigned ec_close_order(void) { return close_order; }
unsigned sc_opens(void) { return opens; }
unsigned sc_releases(void) { return releases; }
const char *sc_events(void) { return event_length ? events : "-"; }
static bool begin_open(void) {
    ++opens;
    bool refused = opens == fail_open;
    event("open:%u:%s", opens, refused ? "refused" : "ok");
    return !refused;
}
static void record_fd(int fd) {
    ec_require(descriptors < 4);
    issued[descriptors] = fd;
    owner[descriptors++] = opens;
}
bool ec_open_file(uint64_t tag, uint64_t *fd) {
    if (!begin_open()) return false;
    int file = memfd_create("vive-lossless", MFD_CLOEXEC);
    ec_require(file >= 0 && write(file, &tag, sizeof tag) == sizeof tag);
    *fd = (uint64_t)file;
    record_fd(file);
    return true;
}
bool ec_open_pair(uint64_t tag, uint64_t *out, uint64_t *in) {
    if (!begin_open()) return false;
    int pair[2];
    ec_require(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair) == 0);
    ec_require(send(pair[0], &tag, sizeof tag, 0) == sizeof tag);
    *out = (uint64_t)pair[0]; *in = (uint64_t)pair[1];
    record_fd(pair[0]); record_fd(pair[1]);
    return true;
}
static unsigned index_of(int fd) {
    unsigned i = 0;
    while (i < descriptors && issued[i] != fd) ++i;
    ec_require(i < descriptors);
    return i;
}
static void finish_fd(int fd) {
    unsigned i = index_of(fd);
    ec_require(close(fd) == 0);
    ec_require(fcntl(fd, F_GETFD) < 0 && errno == EBADF);
    issued[i] = -1;
    close_order = close_order * 10 + i + 1;
    ++closed;
}
static bool publish_release(unsigned identity, uint64_t *word) {
    ++releases;
    ec_require(releases <= 2);
    if (behavior == 1 && identity == 2) *word = 256;
    bool refused = (fail_release & (1u << (releases - 1))) != 0 || (behavior == 2 && identity == 2);
    event("release:%u:%llu:%s", identity, (unsigned long long)*word, refused ? "refused" : "ok");
    return !refused;
}
bool ec_take_file(uint64_t fd, uint64_t *word) {
    unsigned identity = owner[index_of((int)fd)];
    ec_require(pread((int)fd, word, sizeof *word, 0) == sizeof *word);
    finish_fd((int)fd);
    return publish_release(identity, word);
}
bool ec_take_pair(uint64_t out, uint64_t in, uint64_t *word) {
    unsigned identity = owner[index_of((int)out)];
    ec_require(recv((int)in, word, sizeof *word, MSG_WAITALL) == sizeof *word);
    finish_fd((int)out); finish_fd((int)in);
    return publish_release(identity, word);
}
bool sc_primary(uint64_t code, uint64_t *result) {
    event("primary:%llu", (unsigned long long)code);
    *result = code;
    return false;
}
