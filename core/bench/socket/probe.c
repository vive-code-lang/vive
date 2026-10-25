#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <unistd.h>

static const unsigned char frame[] = {11, 29};

static void require(int condition, const char *why) {
    if (!condition) {
        fprintf(stderr, "socket probe failed (%s)\n", why);
        exit(1);
    }
}

struct pair {
    int fd[2];
    unsigned closes[2];
};

static struct pair new_pair(void) {
    struct pair p = {0};
    require(socketpair(AF_UNIX, SOCK_STREAM, 0, p.fd) == 0, "socketpair");
    return p;
}

/* The close ledger counts successful syscalls on each original endpoint.
   No descriptor is opened between close and the deliberate stale use. */
static void close_end(struct pair *p, int side) {
    unsigned char byte;
    require(close(p->fd[side]) == 0, "close endpoint");
    p->closes[side]++;
    require(recv(p->fd[side], &byte, 1, MSG_DONTWAIT) == -1 && errno == EBADF,
            "stale descriptor must fail with EBADF");
}

static void report_closes(const struct pair *p) {
    require(p->closes[0] == 1 && p->closes[1] == 1, "each endpoint closed exactly once");
    printf(" close=%u,%u stale=EBADF\n", p->closes[0], p->closes[1]);
}

static void streamed(void) {
    struct pair p = new_pair();
    unsigned char buf[8];
    require(send(p.fd[0], frame, 1, MSG_NOSIGNAL) == 1, "first byte");
    ssize_t short_read = recv(p.fd[1], buf, sizeof buf, 0);
    require(short_read == 1 && buf[0] == frame[0], "short read");
    require(send(p.fd[0], frame + 1, 1, MSG_NOSIGNAL) == 1, "second byte");
    require(shutdown(p.fd[0], SHUT_WR) == 0, "write-half shutdown");
    require(recv(p.fd[1], buf + 1, 1, 0) == 1 && memcmp(buf, frame, 2) == 0,
            "read the complete frame");
    require(recv(p.fd[1], buf, 2, 0) == 0, "EOF after complete frame");
    require(send(p.fd[1], frame, 2, MSG_NOSIGNAL) == 2, "reverse send after half-close");
    require(recv(p.fd[0], buf, 2, MSG_WAITALL) == 2 && memcmp(buf, frame, 2) == 0,
            "reverse read after half-close");
    close_end(&p, 0);
    close_end(&p, 1);
    printf("stream payload=11,29 first_recv=%zd/8 eof=0 reverse=2/2", short_read);
    report_closes(&p);
}

static void truncated(void) {
    struct pair p = new_pair();
    unsigned char buf[2];
    require(send(p.fd[0], frame, 1, MSG_NOSIGNAL) == 1, "send a frame prefix");
    require(shutdown(p.fd[0], SHUT_WR) == 0, "early write-half shutdown");
    ssize_t n = recv(p.fd[1], buf, sizeof buf, MSG_WAITALL);
    require(n == 1 && buf[0] == frame[0], "incomplete frame at EOF");
    require(recv(p.fd[1], buf, sizeof buf, 0) == 0, "EOF before second byte");
    close_end(&p, 0);
    close_end(&p, 1);
    printf("truncated payload=11 waitall=%zd/2 eof=0", n);
    report_closes(&p);
}

static void cancelled(void) {
    struct pair p = new_pair();
    struct sigaction action = {.sa_handler = SIG_DFL};
    sigemptyset(&action.sa_mask);
    require(sigaction(SIGPIPE, &action, NULL) == 0, "use default SIGPIPE disposition");
    sigset_t signals;
    sigemptyset(&signals);
    sigaddset(&signals, SIGPIPE);
    require(pthread_sigmask(SIG_UNBLOCK, &signals, NULL) == 0, "unblock SIGPIPE");
    close_end(&p, 1);
    require(send(p.fd[0], frame, sizeof frame, MSG_NOSIGNAL) == -1 && errno == EPIPE,
            "send to closed peer must fail with EPIPE");
    close_end(&p, 0);
    printf("cancel peer_closed_before_send result=EPIPE");
    report_closes(&p);
}

static void partial_send(void) {
    struct pair p = new_pair();
    int capacity = 4096;
    socklen_t size = sizeof capacity;
    require(setsockopt(p.fd[0], SOL_SOCKET, SO_SNDBUF, &capacity, size) == 0, "set send buffer");
    require(getsockopt(p.fd[0], SOL_SOCKET, SO_SNDBUF, &capacity, &size) == 0, "get send buffer");
    unsigned char payload[65536], received[sizeof payload];
    for (size_t i = 0; i < sizeof payload; i++) payload[i] = (unsigned char)i;
    ssize_t n = send(p.fd[0], payload, sizeof payload, MSG_DONTWAIT | MSG_NOSIGNAL);
    require(n > 0 && (size_t)n < sizeof payload, "expected a positive short send");
    require(recv(p.fd[1], received, (size_t)n, MSG_WAITALL) == n &&
            memcmp(received, payload, (size_t)n) == 0, "short send delivered exact prefix");
    close_end(&p, 0);
    close_end(&p, 1);
    printf("partial_send sndbuf=%d sent=%zd/%zu delivered=%zd", capacity, n, sizeof payload, n);
    report_closes(&p);
}

struct interrupt {
    pid_t tid;
    pthread_t thread;
    int socket;
};

/* Signal only after Linux reports the target inside read() on the empty
   socket. No producer can wake it and there is no signal restart flag. */
static void *interrupt_read(void *arg) {
    const struct interrupt *t = arg;
    char path[96], state[256];
    snprintf(path, sizeof path, "/proc/self/task/%ld/syscall", (long)t->tid);
    int proc = open(path, O_RDONLY | O_CLOEXEC);
    require(proc >= 0, "open own task syscall");
    for (;;) {
        ssize_t n = pread(proc, state, sizeof state - 1, 0);
        require(n > 0, "read own task syscall");
        state[n] = '\0';
        long nr;
        unsigned long fd;
        if (sscanf(state, "%ld %lx", &nr, &fd) == 2 && nr == SYS_read &&
            fd == (unsigned long)t->socket) break;
        sched_yield();
    }
    require(close(proc) == 0, "close proc observer");
    require(pthread_kill(t->thread, SIGUSR1) == 0, "interrupt blocked read");
    return NULL;
}

static volatile sig_atomic_t delivered;
static void mark_signal(int sig) { delivered = sig; }

static void interrupted(void) {
    struct pair p = new_pair();
    struct sigaction action = {.sa_handler = mark_signal};
    sigemptyset(&action.sa_mask);
    require(sigaction(SIGUSR1, &action, NULL) == 0, "install non-restarting handler");
    sigset_t signals;
    sigemptyset(&signals);
    sigaddset(&signals, SIGUSR1);
    require(pthread_sigmask(SIG_UNBLOCK, &signals, NULL) == 0, "unblock SIGUSR1");
    struct interrupt t = {gettid(), pthread_self(), p.fd[1]};
    pthread_t helper;
    require(pthread_create(&helper, NULL, interrupt_read, &t) == 0, "start observer");
    unsigned char buf[2];
    ssize_t result = read(p.fd[1], buf, sizeof buf);
    int error = errno;
    require(pthread_join(helper, NULL) == 0, "join observer");
    require(result == -1 && error == EINTR && delivered == SIGUSR1, "read returned EINTR");
    require(send(p.fd[0], frame, 2, MSG_NOSIGNAL) == 2, "send after EINTR");
    require(recv(p.fd[1], buf, 2, MSG_WAITALL) == 2 && memcmp(buf, frame, 2) == 0,
            "read complete frame on same socket after EINTR");
    close_end(&p, 0);
    close_end(&p, 1);
    printf("interrupt observed_syscall=read result=EINTR recovered=11,29");
    report_closes(&p);
}

static void reused_descriptor(void) {
    struct pair original = new_pair();
    int stale = original.fd[0];
    close_end(&original, 0);
    /* The next socketpair gets the lowest unused number we just released.
       Neither thread creation nor any other open intervenes here. */
    struct pair fresh = new_pair();
    int reused = fresh.fd[0] == stale ? 0 : 1;
    require(fresh.fd[reused] == stale, "fresh socket must reuse the closed number");
    unsigned char byte = 99, received = 0;
    require(send(stale, &byte, 1, MSG_NOSIGNAL) == 1, "stale integer send");
    require(recv(fresh.fd[1 - reused], &received, 1, MSG_DONTWAIT) == 1 && received == 99,
            "stale integer delivered to unrelated peer");
    require(recv(original.fd[1], &byte, 1, MSG_DONTWAIT) == 0, "original peer saw only EOF");
    close_end(&original, 1);
    close_end(&fresh, 0);
    close_end(&fresh, 1);
    require(original.closes[0] == 1 && original.closes[1] == 1 &&
            fresh.closes[0] == 1 && fresh.closes[1] == 1, "each socket generation closed once");
    printf("reuse same_fd=yes stale_send=99 new_peer=%u original_peer=EOF old_close=1,1 new_close=1,1\n",
           received);
}

int main(void) {
    streamed();
    truncated();
    cancelled();
    partial_send();
    interrupted();
    reused_descriptor();
}
