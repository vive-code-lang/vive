/* Linux test hook. Hold the reply barrier until the driver releases or refuses it. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>

int fdatasync(int fd) {
    char action;
    if (write(atoi(getenv("SYNC_EVENT")), "S", 1) != 1 ||
        read(atoi(getenv("SYNC_RESUME")), &action, 1) != 1 || action == 'F') {
        errno = EIO;
        return -1;
    }
    return syscall(SYS_fdatasync, fd);
}
