/* A refused synchronous append must leave its ordinal available for retry. */
#define _GNU_SOURCE
#include "records.h"
#include <errno.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <unistd.h>
static int fail;
int fdatasync(int fd) {
    if (fail) { errno = EIO; return -1; }
    return syscall(SYS_fdatasync, fd);
}
int main(int argc, char **argv) {
    uint64_t x = 17;
    if (!records_open(argv[1], "records\n", sizeof x) || records_read(&x) != JOURNAL_TERMINAL) return 1;
    fail = 1;
    if (records_append(&x) || records_position() != 0) return 2;
    fail = 0;
    x = 29;
    if (!records_append(&x) || records_position() != 1 || !records_close()) return 3;
    if (!records_open(argv[1], "records\n", sizeof x) || records_read(&x) != JOURNAL_REPLAY || x != 29)
        return 4;
    return records_read(&x) == JOURNAL_TERMINAL && records_close() ? 0 : 5;
}
