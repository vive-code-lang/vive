#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <unistd.h>

static unsigned descriptors, closed;
static int issued[4];
static unsigned close_order;

void ec_require(bool condition) {
    if (!condition) abort();
}

void ec_reset(void) {
    ec_require(descriptors == closed);
    descriptors = closed = close_order = 0;
}

unsigned ec_acquired(void) { return descriptors; }
unsigned ec_closed(void) { return closed; }
unsigned ec_close_order(void) { return close_order; }

bool ec_open_file(uint64_t tag, uint64_t *fd) {
    int f = memfd_create("vive-choice", MFD_CLOEXEC);
    ec_require(f >= 0 && write(f, &tag, sizeof tag) == sizeof tag);
    *fd = (uint64_t)f;
    issued[descriptors++] = f;
    return true;
}

bool ec_open_pair(uint64_t tag, uint64_t *out, uint64_t *in) {
    int pair[2];
    ec_require(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, pair) == 0);
    ec_require(send(pair[0], &tag, sizeof tag, 0) == sizeof tag);
    *out = (uint64_t)pair[0];
    *in = (uint64_t)pair[1];
    issued[descriptors++] = pair[0];
    issued[descriptors++] = pair[1];
    return true;
}

static void finish_fd(int fd) {
    unsigned i = 0;
    while (i < descriptors && issued[i] != fd) ++i;
    ec_require(i < descriptors);
    ec_require(close(fd) == 0);
    ec_require(fcntl(fd, F_GETFD) < 0 && errno == EBADF);
    issued[i] = -1;
    close_order = close_order * 10 + i + 1;
    ++closed;
}

bool ec_take_file(uint64_t fd, uint64_t *word) {
    ec_require(pread((int)fd, word, sizeof *word, 0) == sizeof *word);
    finish_fd((int)fd);
    return true;
}

bool ec_take_pair(uint64_t out, uint64_t in, uint64_t *word) {
    ec_require(recv((int)in, word, sizeof *word, MSG_WAITALL) == sizeof *word);
    finish_fd((int)out);
    finish_fd((int)in);
    return true;
}

