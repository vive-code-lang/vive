#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <unistd.h>

static void report(const char *message) {
    size_t size = strlen(message);
    if (send(3, message, size, 0) != (ssize_t)size)
        _exit(93);
}

int main(int argc, char **argv) {
    alarm(12);
    if (argc != 3 || strcmp(argv[1], "--snapshot") != 0)
        return 91;
    int parent_signal = -1;
    if (prctl(PR_GET_PDEATHSIG, &parent_signal) == -1)
        return 92;
    if (write(STDERR_FILENO, "query: begin\n", 13) != 13)
        return 93;
    int ordinary = strcmp(argv[2], "normal") == 0;
    if (!ordinary && write(STDOUT_FILENO, "partial\n", 8) != 8)
        return 93;
    char ready[32], command;
    snprintf(ready, sizeof ready, "ready %d", parent_signal);
    report(ready);
    if (recv(3, &command, 1, 0) != 1 || command != 'g')
        return 94;
    const char *result = ordinary ? "result=42\n" : "orphan acknowledged\n";
    return write(STDOUT_FILENO, result, strlen(result)) == (ssize_t)strlen(result) ? 0 : 93;
}
