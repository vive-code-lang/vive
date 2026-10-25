#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

typedef unsigned Probe(unsigned fd, const unsigned char *choices, unsigned result);
extern Probe cleanup_mixed, cleanup_live, cleanup_dead;

enum Action { FINISH, DISPOSE, ABORT, WORK };
struct Event { enum Action action; unsigned arg; };
static struct Event seen[2];
static unsigned count;
static int opened_fd;

static void record(enum Action action, unsigned arg) {
    assert(count < 2);
    seen[count++] = (struct Event){action, arg};
}

static void terminal(enum Action action, unsigned fd, unsigned reason) {
    assert(fd == (unsigned)opened_fd && close(opened_fd) == 0);
    record(action, reason);
}

void resource_finish(unsigned fd) { terminal(FINISH, fd, 0); }
void resource_dispose(unsigned fd, unsigned reason) { terminal(DISPOSE, fd, reason); }
void resource_abort(unsigned fd, unsigned reason) { terminal(ABORT, fd, reason); }

unsigned resource_work(unsigned result) {
    int live = fcntl(opened_fd, F_GETFD) >= 0;
    assert(live || errno == EBADF);
    record(WORK, (unsigned)live);
    return result;
}

static void expect(unsigned i, enum Action action, unsigned arg) {
    assert(i < count && seen[i].action == action && seen[i].arg == arg);
}

static void check(Probe probe, int keep_left, int keep_right, enum Action cleanup) {
    for (unsigned first = 0; first < 3; ++first) {
        for (unsigned second = 0; second < 3; ++second) {
            for (unsigned result = 0; result < 3; ++result) {
                unsigned char choices[2] = {first, second};
                opened_fd = open("/dev/null", O_RDONLY);
                assert(opened_fd >= 0);
                count = 0;
                unsigned out = probe(opened_fd, choices, result);
                assert(fcntl(opened_fd, F_GETFD) == -1 && errno == EBADF);
                if (first == 2 || second == 2) {
                    assert(out == 2 && count == 1);
                    expect(0, cleanup, 2);
                } else if (first == 1 ? keep_right : keep_left) {
                    assert(out == result && count == 2);
                    expect(0, WORK, 1);
                    expect(1, cleanup, result);
                } else {
                    assert(out == result && count == 2);
                    expect(0, FINISH, 0);
                    expect(1, WORK, 0);
                }
            }
        }
    }
}

int main(void) {
    check(cleanup_mixed, 1, 0, DISPOSE);
    check(cleanup_live, 1, 1, DISPOSE);
    check(cleanup_dead, 0, 0, ABORT);
    puts("81 file descriptor runs passed");
}
